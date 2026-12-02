"""Disk-backed cascade from the cached pynauty / supports_PBD_new pipeline.

Every labelled parent/divisor incidence survives canonical deduplication.
Coverage sums include its multiplicity. Dead parents invalidate EVERY incident
child orbit; all remaining incident parents are then retested with their own
original divisor labels. Disk IDs never substitute for those divisor labels.
"""
from pathlib import Path
from critical_proofs import accept_batch, export_proofs
from collections import Counter
import json, math, os, shutil, time
import numpy as np
from anton_cache_core import atomic_json
from storage import (raw,allocate,write_array,completed,done,log,syncdir,
                     header_offset,ResultTable)
from worker import CLASS,support_dtype
from support_proofs import WaveArchive
from disk_reclaim import ensure_table,reclaim_pairs,latest_wave,checkpoint_wave,require_space

SCAN=262144

def classification_progress(results):
    p=results.phase_seconds;s=results.oracle_stats
    return (f'candidates={results.rows_done:,}/{results.rows:,} ({100*results.rows_done/max(1,results.rows):.2f}%); '
            f'timed_candidates={results.timed_rows:,}; '
            f'worker_sum_s[weight={p["weight"]:.3f},coverage={p["coverage"]:.3f},critical={p["critical"]:.3f}]; '
            f'critical_calls={s["critical_calls"]:,}; LP={s["complement_lp_calls"]:,}; '
            f'integer_certificates={s["critical_certificates"]:,}; full_lp_s={s["full_lp_seconds"]:.3f}; '
            f'commit_session_s={results.commit_session_seconds:.3f}')

def info(path):return json.loads(Path(path).read_text())

def listfile(path,files):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    names=list(map(str,files))
    if any('\n' in x for x in names):raise ValueError('Newlines in paths unsupported')
    path.write_text(''.join(x+'\n' for x in names));return path

def tasks_done(jobs):
    for meta,arrays in jobs:
        if completed(meta['path']) is None:yield meta,arrays

def disk_accept(meta,result,arrays):
    if arrays:raise ValueError('Unexpected array payload from disk operation')
    if completed(meta['path']) is None:raise RuntimeError('Worker failed to commit disk task')

def sum_field(a,field=None,value=None):
    count=0
    for start in range(0,len(a),SCAN):
        x=a[start:start+SCAN]
        if field is not None:x=x[field]
        count+=int(np.sum(x if value is None else x==value,dtype=np.int64))
    return count

def commit_directory(temp,path):
    for item in Path(temp).iterdir():
        if item.is_file():
            with item.open('rb') as f:os.fsync(f.fileno())
    syncdir(temp);os.replace(temp,path);syncdir(Path(path).parent)

def parent_children(maps,ids,parents,d,partrows):
    result=np.empty((len(ids),d),dtype=np.int64)
    parts=ids//partrows
    for part in np.unique(parts):
        select=parts==part;first=int(part)*partrows;rows=min(partrows,parents-first)
        m=raw(Path(maps)/(str(int(part))+'.bin'),'<i8',(rows,d))
        result[select]=m[ids[select]-first]
        del m
    return result

def allowed_masks(children,alive,words):
    ok=children>=0;valid=np.zeros(children.shape,dtype=np.uint8)
    valid[ok]=alive[children[ok]]
    packed=np.packbits(valid,axis=1,bitorder='little')
    out=np.zeros((len(children),words*8),dtype=np.uint8);out[:,:packed.shape[1]]=packed
    return out.view('<u8')

def export_selected(path,source,mask,count,dtype,columns=None):
    shape=(count,) if columns is None else (count,columns)
    out=np.lib.format.open_memmap(path,mode='w+',dtype=dtype,shape=shape);pos=0
    for start in range(0,len(source),SCAN):
        pick=np.asarray(mask(start,min(len(source),start+SCAN)),dtype=bool)
        x=source[start:start+SCAN][pick];out[pos:pos+len(x)]=x;pos+=len(x)
    if pos!=count:raise RuntimeError('Export count mismatch')
    out.flush();del out


def compute_round(directory,parents_path,weights_path,size,g,args,scheduler):
    start_time=time.monotonic();directory=Path(directory)
    parents=np.load(parents_path,mmap_mode='r',allow_pickle=False)
    weights=np.load(weights_path,mmap_mode='r',allow_pickle=False)
    p,k=parents.shape
    if size!=k+1 or parents.dtype!=np.uint8 or len(weights)!=p:raise ValueError('Parent layout mismatch')
    d=g.d;words=(d+63)//64;edges=p*(len(g.good)-k)
    work=directory/'work'/f'size-{size:03d}';work.mkdir(parents=True,exist_ok=True)
    partrows=max(1,(args.map_memory_mib<<20)//(8*d))
    config={'size':size,'parents':p,'divisors':d,'active_divisors':len(g.good),'generation_rows':args.generation_rows,
            'classify_rows':args.classify_rows,'support_rows':args.support_rows,
            'merge_fan_in':args.merge_fan_in,'part_rows':partrows}
    identity=work/'layout.json'
    if identity.exists() and info(identity)!=config:raise ValueError('Unfinished-size layout settings changed')
    atomic_json(identity,config)
    log(f'SIZE {size}: parents={p:,}; extensions={edges:,}; bounded generation={args.generation_rows:,} rows')
    table=work/'table'
    table_info=ensure_table(work,config,parents,weights_path,args,scheduler)
    if table_info is None:return None
    if table_info['rows']!=edges or table_info['parents']!=p:raise RuntimeError('Incidence table identity mismatch')
    c=int(table_info['children']);log(f'SIZE {size}: distinct canonical candidates={c:,}; incidences={edges:,}')
    if args.stop_after_phase=='sort':return None
    if getattr(args,'sparse_cascade',False):
        from sparse_round import compute_sparse_round
        return compute_sparse_round(directory,work,table,table_info,config,parents,weights,size,g,args,scheduler,start_time)
    cells=raw(table/'cells.bin','u1',(c,size));coverage=raw(table/'coverage.bin','<u8',(c,))
    classification=work/'classification.bin'
    allocated=classification.stat().st_blocks*512 if classification.exists() else 0
    require_space(work,f'size {size} remaining classification',max(0,c*CLASS.itemsize-allocated))
    results=ResultTable(classification,c,CLASS.itemsize)
    try:
        def classification_jobs():
            for a in range(0,c,args.classify_rows):
                if a not in results.finished:
                    b=min(c,a+args.classify_rows)
                    yield {'op':'classify','start':a},[cells[a:b],coverage[a:b]]
        def classify_accept(meta,result,arrays):accept_batch(results,meta['start'],result,arrays,cells,coverage,g,args.critical_policy,CLASS)
        log(f'SIZE {size} classification: NumPy batch coverage; '+classification_progress(results))
        scheduler.map(f'SIZE {size} weights / coverage / critical',classification_jobs(),classify_accept,
                      progress=lambda:classification_progress(results))
        results.assert_complete(args.classify_rows)
        classification_profile=results.profile()
        atomic_json(work/'classification-profile.json',classification_profile)
    finally:results.close()
    classes=raw(classification,CLASS,(c,))
    covered=sum_field(classes,'status',1)+sum_field(classes,'status',2)
    critical_count=sum_field(classes,'status',1);retained=covered-critical_count
    log(f'SIZE {size}: all-parent coverage={covered:,}; critical={critical_count:,}; before cascade={retained:,}')
    if args.stop_after_phase=='classify':return None
    maps=work/'parent-maps';maps.mkdir(exist_ok=True)
    missing_map_bytes=sum(min(partrows,p-first)*d*8 for part,first in enumerate(range(0,p,partrows))
                          if completed(maps/(str(part)+'.bin')) is None)
    require_space(work,f'size {size} remaining parent maps',missing_map_bytes)
    def map_jobs():
        for part,first in enumerate(range(0,p,partrows)):
            path=maps/(str(part)+'.bin')
            if completed(path) is None:
                count=min(partrows,p-first)
                if table_info.get('pairs_layout')=='flat-v1':
                    per_parent=len(g.good)-size+1
                    yield {'op':'map_slice','path':str(path),
                           'expected':{'incidences':count*per_parent},
                           'command':['map-slice',str(table/'pairs.bin'),first*per_parent,count*per_parent,'@OUTPUT@',first,count,d]},[]
                else:
                    yield {'op':'map','path':str(path),'command':['map',str(table/'pairs'/(str(part)+'.bin')),'@OUTPUT@',first,count,d]},[]
    scheduler.map(f'SIZE {size} parent/divisor maps',map_jobs(),disk_accept,args.io_workers)
    reclaim_pairs(work,config,table_info)
    # Committed waves are immutable. An interrupted next wave uses its saved
    # support answers, recreates scratch flags, and repeats propagation safely.
    wave0=work/'wave-00000'
    previous=latest_wave(work,config,c,words)
    if previous is None:
        require_space(work,f'size {size} initial cascade state',c+p*(3+words*8))
        temp=work/'wave-00000.partial'
        if temp.exists():shutil.rmtree(temp)
        temp.mkdir();allocate(temp/'alive.bin',c)
        alive=raw(temp/'alive.bin','u1',(c,),'r+')
        for a in range(0,c,SCAN):alive[a:a+SCAN]=classes['status'][a:a+SCAN]==2
        if c:alive.flush()
        del alive
        for name,nbytes in [('dead.bin',p),('known.bin',p),('needed.bin',p*words*8)]:allocate(temp/name,nbytes)
        with (temp/'pending.bin').open('wb') as f:
            for a in range(0,p,SCAN):np.ones(min(SCAN,p-a),dtype='u1').tofile(f)
        atomic_json(temp/'state.json',{'wave':0,'pending':p,'dead':0,'alive':retained})
        commit_directory(temp,wave0)
        checkpoint_wave(work,wave0,config,c,words)
        previous=wave0
    state=info(previous/'state.json')
    while state['pending']:
        number=state['wave']+1;destination=work/f'wave-{number:05d}';scratch=work/f'support-{number:05d}'
        require_space(work,f'size {size} cascade wave {number}',
                      2*c+p*(3+words*8)+state['pending']*(support_dtype(words).itemsize+8))
        scratch.mkdir(exist_ok=True);pending=raw(previous/'pending.bin','u1',(p,))
        idpath=scratch/'parents.bin'
        if completed(idpath) is None:
            temp=Path(str(idpath)+'.partial');count=0
            with temp.open('wb') as f:
                for a in range(0,p,SCAN):
                    ids=(np.flatnonzero(pending[a:a+SCAN])+a).astype('<u8');ids.tofile(f);count+=len(ids)
                f.flush();os.fsync(f.fileno())
            os.replace(temp,idpath);syncdir(scratch);atomic_json(done(idpath),{'bytes':idpath.stat().st_size,'count':count})
        n=completed(idpath)['count']
        if n!=state['pending']:raise RuntimeError('Pending-parent count mismatch')
        ids=raw(idpath,'<u8',(n,));alive=raw(previous/'alive.bin','u1',(c,))
        known=raw(previous/'known.bin','u1',(p,));needed=raw(previous/'needed.bin','<u8',(p,words))
        dt=support_dtype(words);supportpath=scratch/'answers.bin';answers=ResultTable(supportpath,n,dt.itemsize)
        archive=WaveArchive(directory,k,number)
        try:
            def support_jobs():
                for a in range(0,n,args.support_rows):
                    if a not in answers.finished:
                        b=min(n,a+args.support_rows);which=ids[a:b].astype(np.int64)
                        links=parent_children(maps,which,p,d,partrows)
                        masks=allowed_masks(links,alive,words)
                        yield {'op':'support','start':a},[parents[which],masks,known[which],needed[which],which]
            def support_accept(meta,result,arrays):archive.accept(answers,dt,meta['start'],result,arrays)
            log(f'SIZE {size} cascade wave {number}: testing {n:,} parents')
            scheduler.map(f'SIZE {size} support wave {number}',support_jobs(),support_accept)
            answers.assert_complete(args.support_rows)
            proved=answers.oracle_stats['dead_proofs']
            archive.seal(proved,answers.oracle_stats['maximal_proofs'])
        finally:
            answers.close();archive.close()
        del known,needed,alive,pending
        result=raw(supportpath,dt,(n,));temp=Path(str(destination)+'.partial')
        if temp.exists():shutil.rmtree(temp)
        temp.mkdir()
        for name in ('alive.bin','dead.bin','known.bin','needed.bin'):shutil.copyfile(previous/name,temp/name)
        allocate(temp/'pending.bin',p);allocate(temp/'changed.bin',c)
        dead=raw(temp/'dead.bin','u1',(p,),'r+');known=raw(temp/'known.bin','u1',(p,),'r+');needed=raw(temp/'needed.bin','<u8',(p,words),'r+')
        newdead=0
        for a in range(0,n,SCAN):
            which=ids[a:a+SCAN].astype(np.int64);r=result[a:a+SCAN]
            if dead[which].any():raise RuntimeError('Retesting an already dead parent')
            dead[which]=1-r['supported'];known[which]=r['known'];needed[which]=r['needed'];newdead+=int((r['supported']==0).sum())
        for x in (dead,known,needed):
            if x.size:x.flush()
        del dead,known,needed
        change={'new_dead':0,'removed_children':0,'pending':0}
        if proved!=newdead:raise RuntimeError("Uncertified dead parent before propagation")
        if newdead:
            command=['propagate',str(table),str(maps),p,c,d,partrows,str(previous/'dead.bin'),str(temp/'dead.bin'),str(temp/'alive.bin'),str(temp/'pending.bin'),str(temp/'changed.bin')]
            def accept_propagation(meta,r,arrays):change.update(r)
            # Keep mmap mutation on the coordinator; avoid cross-host stale flag mappings.
            from storage import run_helper
            change.update(run_helper(args.helper,command))
            if change['new_dead']!=newdead:raise RuntimeError('Propagation missed dead parents')
        state={'wave':number,'pending':change['pending'],'dead':state['dead']+newdead,'alive':state['alive']-change['removed_children']}
        actual_alive=sum_field(raw(temp/'alive.bin','u1',(c,)))
        actual_dead=sum_field(raw(temp/'dead.bin','u1',(p,)))
        actual_pending=sum_field(raw(temp/'pending.bin','u1',(p,)))
        if (actual_alive,actual_dead,actual_pending)!=(state['alive'],state['dead'],state['pending']):
            raise RuntimeError('Cascade flags/counts disagree; wave not committed')
        (temp/'changed.bin').unlink();atomic_json(temp/'state.json',state);commit_directory(temp,destination)
        del result,ids
        if n:del r
        previous=destination
        checkpoint_wave(work,previous,config,c,words)
        log(f'SIZE {size} wave {number} committed: new_dead={newdead:,}; removed_children={change["removed_children"]:,}; pending={state["pending"]:,}; alive={state["alive"]:,}')
    if args.stop_after_phase=='cascade':return None
    # Standard output format, streamed in bounded slices for existing analysis.
    alive=raw(previous/'alive.bin','u1',(c,));dead=raw(previous/'dead.bin','u1',(p,))
    maximal_path=work/'maximal.bin';allocate(maximal_path,p);maximal=raw(maximal_path,'u1',(p,),'r+')
    for a in range(0,p,args.support_rows):
        b=min(p,a+args.support_rows);which=np.arange(a,b,dtype=np.int64)
        links=parent_children(maps,which,p,d,partrows);masks=allowed_masks(links,alive,words)
        maximal[a:b]=(~dead[a:b].astype(bool))&(~np.any(masks,axis=1))
    if p:maximal.flush()
    maximum_count=sum_field(maximal);target=directory/f'size-{size:03d}';temp=directory/f'.size-{size:03d}.partial'
    if temp.exists():shutil.rmtree(temp)
    require_space(work,f'size {size} final exports',
                  state['alive']*(size+8)+critical_count*size+(state['dead']+maximum_count)*k+4096)
    temp.mkdir()
    export_selected(temp/'frontier.npy',cells,lambda a,b:alive[a:b],state['alive'],np.uint8,size)
    export_selected(temp/'weights.npy',classes['weight'],lambda a,b:alive[a:b],state['alive'],np.int64)
    export_selected(temp/'critical.npy',cells,lambda a,b:classes['status'][a:b]==1,critical_count,np.uint8,size)
    export_selected(temp/'deadends.npy',parents,lambda a,b:dead[a:b],state['dead'],np.uint8,k)
    export_selected(temp/'maximal.npy',parents,lambda a,b:maximal[a:b],maximum_count,np.uint8,k)
    counts={'critical':critical_count,'deadends':state['dead'],'maximal':maximum_count}
    counters=[edges,edges,c,covered,retained,state['alive'],state['alive']]
    summary={'size':size,'frontier':state['alive'],'counts':counts,'counters':counters,'cascade_waves':state['wave'],
             'classification_profile':classification_profile,
             'round_seconds':time.monotonic()-start_time,'timing_scope':'this invocation, including disk IO/checkpoints; may resume earlier work'}
    export_proofs(results.jpath,temp,g,summary)
    atomic_json(temp/'summary.json',summary);commit_directory(temp,target)
    log(f'SIZE {size} COMPLETE: {counters}; counts={counts}; session_round={summary["round_seconds"]:.3f}s')
    # Explicitly close memmap references before optional scratch removal.
    del parents,weights,cells,coverage,classes,alive,dead,maximal
    return summary
