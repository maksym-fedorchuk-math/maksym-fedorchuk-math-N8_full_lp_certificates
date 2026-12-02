#!/usr/bin/env python3
"""Bounded, disk-backed Anton enumeration with exact incidence bookkeeping."""
from __future__ import annotations
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import argparse,fcntl,hashlib,json,math,shutil,sys,time,traceback
from pathlib import Path
from collections import Counter
import numpy as np
from anton_cache_core import Geometry,atomic_json,digest,verify_critical
from anton_maksym_divisors import verify_installed_sage,export_table
from anton_graph_backends import CellGraphBackend,package_version
from storage import log,syncdir
from worker import Worker
from transport import Scheduler,worker_loop
from rounds import compute_round,commit_directory
from support_proofs import FORMAT,save_geometry
from critical_proofs import FULL, LOOKUP
from unanchored_support import FORMAT as UNANCHORED_FORMAT
from maximal_criticality import POLICY as MAXIMAL_POLICY, review_stage

DEADEND_POLICY = 'anchored-PBD-all-divisors-no-cyclic-shortcut'


def file_hash(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        while b:=f.read(8<<20):h.update(b)
    return h.hexdigest()


def parser():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--n',type=int,choices=(6,7,8,9),default=8)
    p.add_argument('--mpi',action='store_true');p.add_argument('--output-dir',required=True)
    p.add_argument('--validated-criticals', help='Verified catalogue for lookup mode')
    p.add_argument('--critical-policy', choices=(FULL, LOOKUP), default=FULL)
    p.add_argument('--support-test', choices=('anchored','unanchored'), default='anchored')
    p.add_argument('--lp-backend',choices=('scipy','highspy'),default='highspy')
    p.add_argument('--persistent-support',action=argparse.BooleanOptionalAction,default=True)
    p.add_argument('--sparse-cascade',action=argparse.BooleanOptionalAction,default=False)
    p.add_argument('--graph-backend',choices=('native','pynauty'),default='native')
    p.add_argument('--orbit-batch',action=argparse.BooleanOptionalAction,default=True)
    p.add_argument('--max-size',type=int,help='Optional early cutoff; default continues through all divisors and terminal tests')
    p.add_argument('--finalize-workers',type=int,default=32)
    p.add_argument('--finalize-rows',type=int,default=1<<26)
    p.add_argument('--generation-rows',type=int,default=262144)
    p.add_argument('--classify-rows',type=int,default=256)
    p.add_argument('--support-rows',type=int,default=256)
    p.add_argument('--merge-fan-in',type=int,default=32)
    p.add_argument('--map-memory-mib',type=int,default=256)
    p.add_argument('--io-workers',type=int,default=8)
    p.add_argument('--heartbeat',type=int,default=30)
    p.add_argument('--keep-work',action='store_true',help='Keep scratch for completed stages as well as interrupted stages')
    p.add_argument('--stop-after-phase',choices=('generate','sort','classify','cascade'),help='Checkpoint and stop before completing the first unfinished size')
    p.add_argument('--helper',default=str(Path(__file__).with_name('disk_ops')))
    p.add_argument('--kernel-backend',choices=('sage','sympy'),default='sage',help='SymPy is available for small local checks')
    return p


def initial_state(directory):
    target=directory/'initial'
    if target.exists():
        record=json.loads((target/'state.json').read_text())
        for name, checksum in record['sha256'].items():
            if file_hash(target/name)!=checksum:raise ValueError('Initial frontier was modified')
        return record
    temp=directory/'initial.partial'
    if temp.exists():shutil.rmtree(temp)
    temp.mkdir()
    np.save(temp/'frontier.npy',np.empty((1,0),dtype=np.uint8),allow_pickle=False)
    np.save(temp/'weights.npy',np.ones(1,dtype=np.int64),allow_pickle=False)
    record={'size':0,'frontier':1,'cumulative_counts':{},
            'sha256':{name:file_hash(temp/name) for name in ('frontier.npy','weights.npy')}}
    atomic_json(temp/'state.json',record);commit_directory(temp,target)
    return record


def update_critical_text(directory):
    path=directory/'critical.dat';temp=directory/'critical.dat.partial'
    with temp.open('w') as out:
        for stage in sorted(directory.glob('size-[0-9][0-9][0-9]')):
            a=np.load(stage/'critical.npy',mmap_mode='r',allow_pickle=False)
            for row in a:print(tuple(map(int,row)),file=out)
        out.flush();os.fsync(out.fileno())
    os.replace(temp,path);syncdir(directory)

def make_provenance(args,g,sage_version):
    import scipy
    root=Path(__file__).parent
    sources={str(p.relative_to(root)):file_hash(p) for p in root.rglob('*')
             if p.is_file() and (p.suffix in ('.py','.cpp','.c','.h','.in','.txt') or p.name in ('configure','config.guess','config.sub'))
             }
    anchored=args.support_test=='anchored'
    return {'pipeline':'anton-certified-support-and-criticality-v1','good_divisors':list(map(int,g.good)),
            'critical_policy':args.critical_policy, 'critical_proof_format':'sparse-integer-farkas-v1',
            'support_test':args.support_test, 'rank_rejection':False, 'cyclic_shortcut':False,
            'deadend_policy':DEADEND_POLICY if anchored else 'unanchored-PBD-all-divisors-no-cyclic-shortcut',
            'support_proof_format':FORMAT if anchored else UNANCHORED_FORMAT,
            'maximal_criticality_policy':MAXIMAL_POLICY,'geometry':g.manifest,'kernel_sha256':digest(g.K),
            'numpy':np.__version__,'scipy':scipy.__version__,'sage':sage_version,
            'pynauty':package_version('pynauty'),'highspy':package_version('highspy'),
            'sources':sources, 'kernel_backend':args.kernel_backend,
            'lp_backend':args.lp_backend,'graph_backend':args.graph_backend,'orbit_batch':args.orbit_batch,
            'persistent_support':args.persistent_support,'sparse_cascade':args.sparse_cascade}


def main(argv=None):
    args=parser().parse_args(argv)
    if args.critical_policy == FULL and args.validated_criticals:
        raise ValueError('A catalogue is only an input to catalogue-membership mode')
    args.output_dir=str(Path(args.output_dir).resolve());args.helper=str(Path(args.helper).resolve())
    for name in ('generation_rows','classify_rows','support_rows','map_memory_mib','io_workers',
                 'heartbeat','finalize_workers','finalize_rows'):
        if getattr(args,name)<1:raise ValueError(name+' must be positive')
    if args.max_size is not None and args.max_size<1:raise ValueError('max-size must be positive')
    if not 2<=args.merge_fan_in<=128:raise ValueError('merge-fan-in must be 2..128')
    if not Path(args.helper).is_file():raise ValueError('Compile disk_ops.cpp first (the Slurm launcher does this)')
    comm=None;rank=0;scheduler=None;lock=None
    try:
        sage_version=None
        if args.kernel_backend=='sage':
            import sage.all # Before MPI initialization, including direct CLI use.
            from sage.version import version as sage_version
        if args.mpi:
            from mpi4py import MPI
            comm=MPI.COMM_WORLD;rank=comm.Get_rank()
            if comm.Get_size()<2:raise ValueError('MPI mode requires at least 2 ranks')
        elif any(int(os.environ.get(k,'1'))>1 for k in ('SLURM_NTASKS','OMPI_COMM_WORLD_SIZE','PMI_SIZE')):
            raise ValueError('Multiple tasks detected without --mpi')
        directory=Path(args.output_dir)
        if rank==0:
            import scipy
            directory.mkdir(parents=True,exist_ok=True);lock=open(directory/'search.lock','a+')
            fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
            if args.kernel_backend=='sage':verify_installed_sage(args.n)
            log(f'Building exact N={args.n} geometry for support and criticality')
            g=Geometry(args.n,prepare_cycles=False);g.prepare_kernel(args.kernel_backend);g.sage_K=None
            g.good=np.arange(g.d,dtype=np.intp);g.good_flags=np.ones(g.d,dtype=bool)
            provenance=make_provenance(args,g,sage_version)
            catalogue={}
            if args.critical_policy == LOOKUP:
                path=Path(args.validated_criticals) if args.validated_criticals else directory/'criticals.validated.json'
                provenance['catalogue_sha256']=file_hash(path)
                report=json.loads(path.read_text())
                if (report['manifest']!=g.manifest or not report['complete_validation'] or report['not_critical']
                        or report['unresolved'] or len(report['verified'])!=report['unique_cells']):
                    raise ValueError('Incomplete catalogue or different geometry')
                graph=CellGraphBackend(g,'pynauty')
                for r in report['verified']:
                    key=tuple(r['cell'])
                    if (r['kind']!='farkas' or not verify_critical(g,r) or key!=graph.canonical(key)
                            or key in catalogue):
                        raise ValueError('Invalid or duplicate canonical catalogue proof')
                    catalogue[key]=r
            manifest=directory/'manifest.json'
            if manifest.exists() and json.loads(manifest.read_text())!=provenance:
                raise ValueError('Checkpoint policies, source, or geometry differ; use a new output directory')
            if not manifest.exists():
                if (directory/'work').exists() or (directory/'initial').exists() or list(directory.glob('size-*')):
                    raise ValueError('Unidentified checkpoint in output directory')
                atomic_json(manifest,provenance);export_table(args.n,directory/'divisors.json')
            save_geometry(directory,g,provenance['support_proof_format'])
            initial=initial_state(directory)
            log(f"POLICIES: criticality={args.critical_policy}; support={args.support_test}; "
                f"divisors={g.d}; F-curve rows={len(g.rows)}; cyclic shortcut OFF; rank rejection OFF")
            payload=(g,catalogue,initial)
        else:payload=None
        if comm is not None:payload=comm.bcast(payload,root=0)
        g,catalogue,initial=payload
        worker=Worker(g,catalogue,args,rank)
        if rank!=0:worker_loop(comm,worker);return 0
        scheduler=Scheduler(worker,comm,args.heartbeat)
        parents=directory/'initial/frontier.npy';weights=directory/'initial/weights.npy'
        maximum=args.max_size or len(g.good)+1;cumulative=Counter(initial['cumulative_counts']);complete=True
        if initial['size']>maximum:raise ValueError('max-size precedes imported size')
        for size in range(initial['size']+1,maximum+1):
            if not len(np.load(parents,mmap_mode='r',allow_pickle=False)):break
            stage=directory/f'size-{size:03d}'
            if stage.exists():
                summary=json.loads((stage/'summary.json').read_text());log(f'SIZE {size} already complete: frontier={summary["frontier"]:,}')
            else:
                summary=compute_round(directory,parents,weights,size,g,args,scheduler)
                if summary is None:
                    log(f'CHECKPOINT STOP after {args.stop_after_phase}; resume without --stop-after-phase to continue');complete=False;break
            decision=review_stage(stage,summary,g)
            summary['maximal_criticality']=decision
            cumulative['maximal_lp_critical']+=decision['critical']
            cumulative['maximal_lp_noncritical']+=decision['noncritical']
            cumulative.update(summary['counts'])
            summary['cumulative_counts']=dict(cumulative);atomic_json(stage/'summary.json',summary)
            parents=stage/'frontier.npy';weights=stage/'weights.npy'
            if decision['noncritical']:
                log(f'POTENTIAL_COUNTEREXAMPLES: {decision["noncritical"]:,} LP-noncritical maximal parents; see {stage}/maximal-criticality.jsonl')
                break
            if not args.keep_work:
                work=directory/'work'/f'size-{size:03d}'
                if work.exists():log(f'SIZE {size}: checkpoint committed; removing completed scratch');shutil.rmtree(work)
        update_critical_text(directory)
        remaining=len(np.load(parents,mmap_mode='r',allow_pickle=False))
        outcome=('CHECKPOINT_STOP' if not complete else
                 'POTENTIAL_COUNTEREXAMPLES' if cumulative['maximal_lp_noncritical'] else
                 'FRONTIER_EXHAUSTED' if remaining==0 else 'SIZE_LIMIT_REACHED')
        atomic_json(directory/'status.json',{'outcome':outcome,'N':args.n,'family':'all stable bipartitions',
            'frontier':remaining,'no_counterexample_found':not cumulative['maximal_lp_noncritical'],
            'absence_search_completed':outcome=='FRONTIER_EXHAUSTED',
            'critical_policy':args.critical_policy, 'support_test':args.support_test,'last_frontier_file':str(parents),'cumulative_counts':dict(cumulative)})
        log(f'RESULT {outcome}: N={args.n}; all divisors; frontier={remaining:,}; potential_counterexamples={cumulative["maximal_lp_noncritical"]:,}')
        scheduler.close();scheduler=None
        return 0
    except BaseException:
        traceback.print_exc()
        if comm is not None and comm.Get_size()>1:comm.Abort(1)
        return 2
    finally:
        if lock is not None:lock.close()

if __name__=='__main__':raise SystemExit(main())
