"""Sparse, write-ahead cascade transitions and bounded LP/cascade interleaving.

Alive includes untested candidates. Only committed LP/coverage rejections or
incident dead parents remove children. LP status and cascade removal are
separate: status 3 means removed before testing, never LP-infeasible.

A durable event contains every assignment before mutable flags are touched.
Recovery replays the one event newer than head.json. Assignments are
idempotent; no whole-state copy is made per wave.
"""
from pathlib import Path
from critical_proofs import accept_batch, export_proofs
import os,shutil,time
import numpy as np
from anton_cache_core import atomic_json
from storage import raw,allocate,syncdir,run_helper,ResultTable,completed,log,done
from worker import CLASS,support_dtype
from support_proofs import WaveArchive
from rounds import (SCAN,info,commit_directory,parent_children,allowed_masks,
                    export_selected,sum_field,disk_accept,classification_progress)
from disk_reclaim import reclaim_pairs,require_space


def ids_from_mask(path,count,select):
    total=0
    with Path(path).open('wb') as f:
        for a in range(0,count,SCAN):
            b=min(count,a+SCAN);ids=(np.flatnonzero(select(a,b))+a).astype('<u8')
            ids.tofile(f);total+=len(ids)
        f.flush();os.fsync(f.fileno())
    return total


class SparseCascade:
    def __init__(self,work,table,maps,p,c,d,words,partrows,helper,initial_alive=None):
        self.root=Path(work)/'sparse-cascade';self.table=Path(table);self.maps=Path(maps)
        self.p=p;self.c=c;self.d=d;self.words=words;self.partrows=partrows;self.helper=helper
        layout={'version':1,'parents':p,'children':c,'divisors':d,'words':words,'part_rows':partrows}
        if not self.root.exists():
            temp=Path(str(self.root)+'.partial')
            if temp.exists():shutil.rmtree(temp)
            temp.mkdir();flags=temp/'flags';flags.mkdir()
            for name,n in [('alive.bin',c),('dead.bin',p),('known.bin',p),('needed.bin',p*words*8)]:allocate(flags/name,n)
            alive=raw(flags/'alive.bin','u1',(c,),'r+');alive_count=0
            for a in range(0,c,SCAN):
                b=min(c,a+SCAN);alive[a:b]=1 if initial_alive is None else initial_alive(a,b)
                alive_count+=int(alive[a:b].sum())
            if c:alive.flush()
            del alive
            with (temp/'initial-pending.bin').open('wb') as f:
                for a in range(0,p,SCAN):np.arange(a,min(p,a+SCAN),dtype='<u8').tofile(f)
                f.flush();os.fsync(f.fileno())
            for path in flags.iterdir():
                with path.open('rb') as f:os.fsync(f.fileno())
            syncdir(flags);atomic_json(temp/'layout.json',layout)
            atomic_json(temp/'head.json',{'epoch':0,'pending':p,'pending_file':'initial-pending.bin',
                'alive':alive_count,'dead':0,'classified_until':0,'support_waves':0,'lp_pruned_untested':0})
            commit_directory(temp,self.root)
        if info(self.root/'layout.json')!=layout:raise ValueError('Sparse cascade layout differs')
        self.flags=self.root/'flags';self.head=info(self.root/'head.json')
        # At most one prepared event can be newer than the durable head.
        event=self.root/f'event-{self.head["epoch"]+1:07d}'
        if event.exists():self._apply(event)

    def flag(self,name,dtype,shape,mode='r'):
        return raw(self.flags/name,dtype,shape,mode)

    def _apply(self,event):
        spec=info(event/'event.json')
        if spec['before']!=self.head:raise RuntimeError('Sparse write-ahead predecessor differs')
        alive=self.flag('alive.bin','u1',(self.c,),'r+')
        dead=self.flag('dead.bin','u1',(self.p,),'r+')
        known=self.flag('known.bin','u1',(self.p,),'r+')
        needed=self.flag('needed.bin','<u8',(self.p,self.words),'r+')
        for name,target,value in [('removed.bin',alive,0),('newdead.bin',dead,1)]:
            n=(event/name).stat().st_size//8;x=raw(event/name,'<u8',(n,))
            for a in range(0,n,SCAN):target[x[a:a+SCAN].astype(np.intp)]=value
            del x
        if spec['support_count']:
            n=spec['support_count'];ids=raw(event/'support-ids.bin','<u8',(n,))
            result=raw(event/'support-answers.bin',support_dtype(self.words),(n,))
            for a in range(0,n,SCAN):
                which=ids[a:a+SCAN].astype(np.intp);r=result[a:a+SCAN]
                known[which]=r['known'];needed[which]=r['needed']
            del ids,result
        for x in (alive,dead,known,needed):
            if x.size:x.flush()
        del alive,dead,known,needed
        for path in self.flags.iterdir():
            with path.open('rb') as f:os.fsync(f.fileno())
        atomic_json(self.root/'head.json',spec['after']);syncdir(self.root)
        self.head=spec['after']
        # Old events are no longer needed after flags and the new head are
        # durable. Retain the current pending file and latest event only.
        old=self.root/f'event-{self.head["epoch"]-1:07d}'
        if old.exists():shutil.rmtree(old);syncdir(self.root)

    def transition(self,rejected_path=None,support_ids=None,support_answers=None,classified_until=None,skipped=0):
        epoch=self.head['epoch']+1;event=self.root/f'event-{epoch:07d}';temp=Path(str(event)+'.partial')
        if temp.exists():shutil.rmtree(temp)
        temp.mkdir();count=0
        if support_ids is not None:
            count=Path(support_ids).stat().st_size//8
            if count!=self.head['pending']:raise RuntimeError('Sparse support count differs')
            os.link(support_ids,temp/'support-ids.bin');os.link(support_answers,temp/'support-answers.bin')
            ids=raw(support_ids,'<u8',(count,));r=raw(support_answers,support_dtype(self.words),(count,))
            with (temp/'newdead.bin').open('wb') as f:
                for a in range(0,count,SCAN):ids[a:a+SCAN][r['supported'][a:a+SCAN]==0].tofile(f)
                f.flush();os.fsync(f.fileno())
            del ids,r
        else:allocate(temp/'newdead.bin',0)
        if rejected_path is None:allocate(temp/'rejected.bin',0)
        else:os.link(rejected_path,temp/'rejected.bin')
        newdead_count=(temp/'newdead.bin').stat().st_size//8
        reject_count=(temp/'rejected.bin').stat().st_size//8
        changed_bound=min(self.c,newdead_count*self.d+reject_count)
        pending_bound=min(self.p,changed_bound*self.d+(self.head['pending'] if support_ids is None else 0))
        marker_bound=min(self.c,changed_bound*4096)+min(self.p,pending_bound*4096)+min(self.p,newdead_count*4096)
        require_space(self.root,'sparse transition lists/markers',8*(changed_bound+pending_bound)+marker_bound)
        command=['delta',self.table,self.maps,self.p,self.c,self.d,self.partrows,
            self.flags/'dead.bin',self.flags/'alive.bin',temp/'newdead.bin',temp/'rejected.bin',temp]
        if support_ids is None and self.head['pending']:command.append(self.root/self.head['pending_file'])
        delta=run_helper(self.helper,command)
        after={**self.head,'epoch':epoch,'pending':delta['pending'],
            'pending_file':f'event-{epoch:07d}/pending.bin',
            'alive':self.head['alive']-delta['removed_children'],'dead':self.head['dead']+delta['new_dead'],
            'support_waves':self.head['support_waves']+int(support_ids is not None),
            'lp_pruned_untested':self.head['lp_pruned_untested']+skipped}
        if classified_until is not None:after['classified_until']=classified_until
        atomic_json(temp/'event.json',{'before':self.head,'after':after,'support_count':count,'delta':delta})
        commit_directory(temp,event)
        self._apply(event)
        log(f'SPARSE epoch {epoch}: new_dead={delta["new_dead"]:,}; removed_children={delta["removed_children"]:,}; '
            f'pending={after["pending"]:,}; alive={after["alive"]:,}; classified_until={after["classified_until"]:,}')
        if support_ids is not None:
            shutil.rmtree(Path(support_ids).parent);syncdir(self.root)

    def drain(self,parents,args,scheduler):
        while self.head['pending']:
            n=self.head['pending'];scratch=self.root/f'support-{self.head["epoch"]+1:07d}';scratch.mkdir(exist_ok=True)
            idpath=scratch/'parents.bin'
            if not idpath.exists():
                os.link(self.root/self.head['pending_file'],idpath);syncdir(scratch)
            ids=raw(idpath,'<u8',(n,));dt=support_dtype(self.words);path=scratch/'answers.bin'
            allocated=path.stat().st_blocks*512 if path.exists() else 0
            require_space(self.root,'sparse support answers',max(0,n*dt.itemsize-allocated))
            answers=ResultTable(path,n,dt.itemsize)
            alive=self.flag('alive.bin','u1',(self.c,));known=self.flag('known.bin','u1',(self.p,))
            needed=self.flag('needed.bin','<u8',(self.p,self.words))
            archive=WaveArchive(args.output_dir,parents.shape[1],self.head["support_waves"]+1)
            try:
                def jobs():
                    for a in range(0,n,args.support_rows):
                        if a in answers.finished:continue
                        b=min(n,a+args.support_rows);which=ids[a:b].astype(np.intp)
                        links=parent_children(self.maps,which,self.p,self.d,self.partrows)
                        masks=allowed_masks(links,alive,self.words)
                        yield {'op':'support','start':a},[parents[which],masks,known[which],needed[which],which]
                def accept(meta,result,arrays):archive.accept(answers,dt,meta['start'],result,arrays)
                scheduler.map(f'SPARSE support epoch {self.head["epoch"]+1}',jobs(),accept)
                answers.assert_complete(args.support_rows)
                proved=sum_field(raw(path,dt,(n,)), 'supported', 0)
                archive.seal(proved,answers.oracle_stats['maximal_proofs'])
                profile=answers.profile()
            finally:
                answers.close();archive.close()
            del ids,alive,known,needed
            # Keep a compact aggregate before discarding per-wave scratch.
            profilepath=self.root/'support-profile.json';total=info(profilepath) if profilepath.exists() else {}
            # Aggregate keyed by epoch prevents double-accounting after a kill.
            total[str(self.head['epoch']+1)]=profile;atomic_json(profilepath,total)
            self.transition(support_ids=idpath,support_answers=path)


def build_maps(work,table,table_info,config,args,scheduler,g,size):
    p=config['parents'];d=g.d;partrows=config['part_rows'];maps=work/'parent-maps';maps.mkdir(exist_ok=True)
    missing=sum(min(partrows,p-first)*d*8 for part,first in enumerate(range(0,p,partrows)) if completed(maps/f'{part}.bin') is None)
    require_space(work,f'size {size} sparse maps',missing)
    def jobs():
        for part,first in enumerate(range(0,p,partrows)):
            path=maps/f'{part}.bin'
            if completed(path) is not None:continue
            count=min(partrows,p-first)
            if table_info.get('pairs_layout')=='flat-v1':
                per_parent=len(g.good)-size+1
                yield {'op':'map_slice','path':str(path),'expected':{'incidences':count*per_parent},
                    'command':['map-slice',str(table/'pairs.bin'),first*per_parent,count*per_parent,'@OUTPUT@',first,count,d]},[]
            else:yield {'op':'map','path':str(path),'command':['map',str(table/'pairs'/f'{part}.bin'),'@OUTPUT@',first,count,d]},[]
    scheduler.map(f'SIZE {size} sparse parent maps',jobs(),disk_accept,args.io_workers)
    reclaim_pairs(work,config,table_info);return maps


def compute_sparse_round(directory,work,table,table_info,config,parents,weights,size,g,args,scheduler,start_time):
    p,k=parents.shape;d=g.d;words=(d+63)//64;c=int(table_info['children']);partrows=config['part_rows']
    cells=raw(table/'cells.bin','u1',(c,size));coverage=raw(table/'coverage.bin','<u8',(c,))
    maps=build_maps(work,table,table_info,config,args,scheduler,g,size)
    classification=work/'classification.bin'
    allocated=classification.stat().st_blocks*512 if classification.exists() else 0
    require_space(work,'sparse classification results',max(0,c*CLASS.itemsize-allocated))
    results=ResultTable(classification,c,CLASS.itemsize)
    interleave=getattr(args,'interleave_lp',False) and args.stop_after_phase!='classify'
    state=None
    try:
        if interleave:
            require_space(work,'sparse mutable cascade flags',c+p*(2+words*8))
            state=SparseCascade(work,table,maps,p,c,d,words,partrows,args.helper)
            # Recover a preceding LP event before submitting more work.
            if state.head['classified_until']:state.drain(parents,args,scheduler)
        width=args.classify_rows*max(1,scheduler.workers)*getattr(args,'interleave_batches',4) if interleave else max(c,1)
        begin=state.head['classified_until'] if state is not None else 0
        for first in range(begin,c,width):
            end=min(c,first+width)
            alive=state.flag('alive.bin','u1',(c,)) if state is not None else None
            def jobs():
                for a in range(first,end,args.classify_rows):
                    if a in results.finished:continue
                    b=min(end,a+args.classify_rows);arrays=[cells[a:b],coverage[a:b]]
                    if alive is not None:arrays.append(alive[a:b].copy())
                    yield {'op':'classify','start':a},arrays
            def accept(meta,result,arrays):accept_batch(results,meta['start'],result,arrays,cells,coverage,g,args.critical_policy,CLASS)
            scheduler.map(f'SIZE {size} LP window {first:,}:{end:,}',jobs(),accept,progress=lambda:classification_progress(results))
            del alive
            if state is not None:
                classes=raw(classification,CLASS,(c,));rejected=work/'lp-rejected-window.bin';skipped=0
                with rejected.open('wb') as f:
                    for a in range(first,end,SCAN):
                        b=min(end,a+SCAN);status=classes['status'][a:b]
                        (np.flatnonzero((status==0)|(status==1))+a).astype('<u8').tofile(f)
                        skipped+=int(np.sum(status==3))
                    f.flush();os.fsync(f.fileno())
                del classes
                state.transition(rejected_path=rejected,classified_until=end,skipped=skipped)
                state.drain(parents,args,scheduler)
        results.assert_complete(args.classify_rows);classification_profile=results.profile()
        atomic_json(work/'classification-profile.json',classification_profile)
    finally:results.close()
    classes=raw(classification,CLASS,(c,))
    if args.stop_after_phase=='classify':return None
    if state is None:
        state=SparseCascade(work,table,maps,p,c,d,words,partrows,args.helper,
                            initial_alive=lambda a,b:classes['status'][a:b]==2)
        state.drain(parents,args,scheduler)
    if args.stop_after_phase=='cascade':return None
    alive=state.flag('alive.bin','u1',(c,));dead=state.flag('dead.bin','u1',(p,))
    if sum_field(alive)!=state.head['alive'] or sum_field(dead)!=state.head['dead']:raise RuntimeError('Sparse final flags/counts disagree')
    for a in range(0,c,SCAN):
        if np.any((alive[a:a+SCAN]!=0)&(classes['status'][a:a+SCAN]!=2)):raise RuntimeError('Untested child reached final frontier')
    covered=sum_field(classes,'status',1)+sum_field(classes,'status',2)
    critical_count=sum_field(classes,'status',1);retained=sum_field(classes,'status',2);skipped=sum_field(classes,'status',3)
    maximal_path=work/'maximal.bin';allocate(maximal_path,p);maximal=raw(maximal_path,'u1',(p,),'r+')
    for a in range(0,p,args.support_rows):
        b=min(p,a+args.support_rows);which=np.arange(a,b,dtype=np.intp)
        links=parent_children(maps,which,p,d,partrows);masks=allowed_masks(links,alive,words)
        maximal[a:b]=(~dead[a:b].astype(bool))&(~np.any(masks,axis=1))
    if p:maximal.flush()
    maximum_count=sum_field(maximal);target=directory/f'size-{size:03d}';temp=directory/f'.size-{size:03d}.partial'
    if temp.exists():shutil.rmtree(temp)
    temp.mkdir()
    export_selected(temp/'frontier.npy',cells,lambda a,b:alive[a:b],state.head['alive'],np.uint8,size)
    export_selected(temp/'weights.npy',classes['weight'],lambda a,b:alive[a:b],state.head['alive'],np.int64)
    export_selected(temp/'critical.npy',cells,lambda a,b:classes['status'][a:b]==1,critical_count,np.uint8,size)
    export_selected(temp/'deadends.npy',parents,lambda a,b:dead[a:b],state.head['dead'],np.uint8,k)
    export_selected(temp/'maximal.npy',parents,lambda a,b:maximal[a:b],maximum_count,np.uint8,k)
    counts={'critical':critical_count,'deadends':state.head['dead'],'maximal':maximum_count}
    summary={'size':size,'frontier':state.head['alive'],'counts':counts,
        'counters':[table_info['rows'],table_info['rows'],c,covered,retained,state.head['alive'],state.head['alive']],
        'cascade_waves':state.head['support_waves'],'cascade_epochs':state.head['epoch'],
        'classification_profile':classification_profile,'cascade_pruned_before_lp':skipped,
        'classification_scope':'all covered candidates before cascade',
        'support_profile':info(state.root/'support-profile.json') if (state.root/'support-profile.json').exists() else {},
        'round_seconds':time.monotonic()-start_time,'timing_scope':'this invocation including IO/checkpoints; may resume earlier work'}
    export_proofs(results.jpath,temp,g,summary)
    atomic_json(temp/'summary.json',summary);commit_directory(temp,target)
    log(f'SIZE {size} COMPLETE: frontier={state.head["alive"]:,}; counts={counts}; skipped_LP={skipped:,}; round={summary["round_seconds"]:.3f}s')
    return summary
