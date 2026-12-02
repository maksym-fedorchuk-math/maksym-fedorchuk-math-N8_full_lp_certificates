from pathlib import Path
from collections import Counter
import json, math, os, shutil, time
from support_proofs import Prover, pack
import numpy as np
from anton_cache_core import Oracle,indices,atomic_json
from critical_proofs import CriticalClassifier
from unanchored_support import UnanchoredSupport
from anton_graph_backends import CellGraphBackend
from storage import completed,finish_file,run_helper,syncdir,done

CLASS=np.dtype([('weight','<u8'),('status','u1')]) # 0 coverage, 1 critical, 2 retained, 3 untested cascade removal

def support_dtype(words):return np.dtype([('supported','u1'),('known','u1'),('needed','<u8',(words,))])

def generation_records(parents,d,start,graph,good=None,parent_weights=None,orbit_batch=True):
    """Anton's array generation, bounded by one worker task.

    Keep row-major parent/divisor order and EVERY labelled incidence. Graph
    calls still operate individually; numpy.fromiter avoids row assignments
    and a batch-sized Python list of canonical tuples.
    """
    p,k=parents.shape;t=time.perf_counter()
    good=np.arange(d,dtype=np.intp) if good is None else np.asarray(good,dtype=np.intp)
    permitted=np.zeros(d,dtype=bool);permitted[good]=True
    if parents.size and not permitted[parents].all():raise ValueError('Parent outside allowed divisor family')
    count=p*(len(good)-k)
    if count<0:raise ValueError('Parent larger than allowed family')
    unused=np.broadcast_to(permitted,(p,d)).copy()
    unused[np.arange(p)[:,None],parents]=False
    parent_id,divisor=np.nonzero(unused)
    if len(divisor)!=count:raise ValueError('Parents must contain distinct divisors')
    rec=np.empty(count,dtype=[('cell','u1',(k+1,)),('edge','<u8')])
    rec['edge']=(parent_id.astype(np.uint64)+np.uint64(start))*np.uint64(d)+divisor.astype(np.uint64)
    native_stats={}
    if hasattr(graph,'extensions'):
        del unused,parent_id,divisor
        generated=time.perf_counter()
        rec['cell'],native_stats=graph.extensions(parents,good,parent_weights,orbit_batch)
    else:
        candidates=np.empty((count,k+1),dtype=np.uint8)
        candidates[:,:k]=parents[parent_id];candidates[:,k]=divisor
        del unused,parent_id,divisor
        generated=time.perf_counter();canonical=graph.canonical
        rec['cell']=np.fromiter((canonical(c) for c in candidates),
                               dtype=np.dtype((np.uint8,(k+1,))),count=count)
        del candidates
    canonicalized=time.perf_counter()
    order=np.lexsort((rec['edge'],*(rec['cell'][:,i] for i in range(k+1))))
    rec=rec[order]
    return rec,{'generation':generated-t,'canonical':canonicalized-generated,
                'local_sort':time.perf_counter()-canonicalized,**native_stats}


def classify_arrays(cells,coverage,graph,oracle,enabled=None):
    """Classify each covered canonical row in batch order."""
    count,k=cells.shape;t=time.perf_counter();weight=graph.weight
    active=np.arange(count) if enabled is None else np.flatnonzero(enabled)
    weights=np.zeros(count,dtype=np.uint64)
    weights[active]=(graph.weights(cells[active]) if hasattr(graph,'weights') else
             np.fromiter((weight(cells[j]) for j in active),dtype=np.uint64,count=len(active)))
    weighted=time.perf_counter()
    targets=weights*np.uint64(k)
    if np.any(coverage[active]>targets[active]):raise ValueError('All-parent coverage exceeds orbit weight times size')
    eligible=active[coverage[active]==targets[active]]
    result=np.zeros(count,dtype=CLASS);result['weight']=weights
    if enabled is not None:result['status'][np.asarray(enabled)==0]=3
    filtered=time.perf_counter();critical=oracle.critical
    rejected=(oracle.critical_many(cells[eligible]) if hasattr(oracle,'critical_many') else
              np.fromiter((critical(cells[j]) for j in eligible),dtype=bool,count=len(eligible)))
    checked=time.perf_counter()
    result['status'][eligible]=np.where(rejected,1,2)
    return result,{'count':count,'covered':len(eligible),'critical':int(rejected.sum()),
                   'phase_seconds':{'weight':weighted-t,'coverage':filtered-weighted,
                                    'critical':checked-filtered,
                                    'result_pack':time.perf_counter()-checked}}

class Worker:
    def __init__(self,g,catalogue,args,rank=0):
        self.g=g;self.args=args;self.rank=rank
        self.support_prover=Prover(g)
        if not hasattr(g,"good"):
            g.good=np.arange(g.d,dtype=np.intp);g.good_flags=np.ones(g.d,dtype=bool)
        if getattr(args,'graph_backend','pynauty')=='native':
            from native_graph import NativeCellGraph
            self.graph=NativeCellGraph(g)
        else:self.graph=CellGraphBackend(g,'pynauty')
        self.oracle = Oracle(g, witness_capacity=0, lp_mode='numerical', backend=args.lp_backend)
        self.oracle.persistent_support = args.persistent_support and args.lp_backend == 'highspy'
        self.classifier = CriticalClassifier(self.oracle, args.critical_policy, catalogue)
        self.unanchored = (UnanchoredSupport(g, self.oracle.persistent_support)
                           if args.support_test == 'unanchored' else None)
        self.helper=Path(args.helper).resolve();self.words=(g.d+63)//64

    def execute(self,meta,arrays):
        t=time.perf_counter();cpu=time.process_time();before=self.oracle.stats.copy()
        op=meta['op'];out=[]
        if op=='generate':
            path=Path(meta['path']);info=completed(path)
            if info is None:
                parents=arrays[0];k=parents.shape[1]+1;d=self.g.d
                count=len(parents)*(len(self.g.good)-k+1)
                if count>self.args.generation_rows:raise ValueError('Generation batch exceeded bound')
                rec,phases=generation_records(parents,d,meta['start'],self.graph,self.g.good,
                    arrays[1] if len(arrays)>1 else None,getattr(self.args,'orbit_batch',True))
                path.parent.mkdir(parents=True,exist_ok=True);temp=Path(str(path)+'.partial')
                with temp.open('wb') as f:rec.tofile(f);f.flush();os.fsync(f.fileno())
                info=finish_file(temp,path,{'rows':count,'parent_start':meta['start'],'parents':len(parents),'phase_seconds':phases})
        elif op in ('merge','finalize','map'):
            path=Path(meta['path']);info=completed(path)
            # Recover a directory renamed just before its external marker was
            # written. The result record is committed inside the directory.
            if info is None and op=='finalize' and path.is_dir():
                info=json.loads((path/'result.json').read_text())
                atomic_json(done(path),info);syncdir(path.parent)
            if info is None:
                path.parent.mkdir(parents=True,exist_ok=True);temp=Path(str(path)+'.partial')
                if temp.is_dir():shutil.rmtree(temp)
                elif temp.exists():temp.unlink()
                cmd=[temp if x=='@OUTPUT@' else x for x in meta['command']]
                info=run_helper(self.helper,cmd)
                if op=='finalize':
                    atomic_json(temp/'result.json',info)
                    syncdir(temp/'pairs');syncdir(temp);os.replace(temp,path);syncdir(path.parent)
                    atomic_json(done(path),info);syncdir(path.parent)
                else:info=finish_file(temp,path,info)
        elif op in ('finalize_plan','finalize_shard','finalize_assemble','map_slice'):
            from parallel_finalize import execute_task
            info=execute_task(self.helper,meta)
        elif op=='propagate':
            info=run_helper(self.helper,meta['command'])
        elif op=='classify':
            cells,coverage=arrays[:2]
            if len(cells)>self.args.classify_rows:raise ValueError('Classification batch exceeded bound')
            if len(arrays) != 2:
                raise ValueError('Coverage must precede criticality and cascade')
            self.classifier.proofs.clear()
            result,info=classify_arrays(cells,coverage,self.graph,self.classifier)
            out=[result.view(np.uint8).reshape(len(result),CLASS.itemsize), pack(self.classifier.proofs)]
        elif op=='support':
            parents,allowed,known,needed=arrays[:4]
            parent_ids=arrays[4] if len(arrays)==5 else None
            records=[]; dead_proofs=0; maximal_proofs=0
            if len(parents)>self.args.support_rows:raise ValueError('Support batch exceeded bound')
            dt=support_dtype(self.words);result=np.zeros(len(parents),dtype=dt)
            for j,p in enumerate(parents):
                mask=sum(int(x)<<(64*w) for w,x in enumerate(allowed[j]));T=tuple(indices(mask))
                old=sum(int(x)<<(64*w) for w,x in enumerate(needed[j])) if known[j] else None
                parent=tuple(map(int,p))
                if self.unanchored is not None:
                    ok,used,proof=self.unanchored.decide(parent,T,old)
                elif parent_ids is not None and parent and not mask:
                    ok,proof=self.support_prover.childless(parent)
                    used=0 if ok else None
                else:
                    ok,used=self.oracle.support(parent,T,old)
                    if parent_ids is not None and not ok:
                        proof=self.support_prover.separator(parent,mask)
                if parent_ids is not None and (not ok or (parent and not mask)):
                    records.append([int(parent_ids[j]),parent,hex(mask),"positive" if ok else "dead",proof])
                    dead_proofs+=int(not ok); maximal_proofs+=int(ok)
                result['supported'][j]=ok;result['known'][j]=used is not None
                if used is not None:
                    for w in range(self.words):result['needed'][j,w]=(used>>(64*w))&((1<<64)-1)
            out=[result.view(np.uint8).reshape(len(result),dt.itemsize)]
            info={'count':len(parents)}
            if parent_ids is not None:
                out.append(pack(records))
                info.update(dead_proofs=dead_proofs,maximal_proofs=maximal_proofs)
        else:raise ValueError('Unknown worker operation '+op)
        stats=dict(self.oracle.stats-before)
        if op=='support' and parent_ids is not None:stats.update(dead_proofs=dead_proofs,maximal_proofs=maximal_proofs)
        info={**info,'stats':stats,'worker_seconds':time.perf_counter()-t,'cpu_seconds':time.process_time()-cpu}
        return info,out
