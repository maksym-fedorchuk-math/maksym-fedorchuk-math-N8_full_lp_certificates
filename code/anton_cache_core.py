"""Exact cache certificates and numerical/exact oracles for Anton-Maksym cells.

No enumeration is run on import. Sage is needed for production kernel setup,
exact fallbacks, and canonicalization. Pure certificate checks are ordinary Python.
"""
from __future__ import annotations
import ast
from collections import Counter, OrderedDict
from fractions import Fraction
from itertools import combinations, permutations
import hashlib
import json
import math
import os
import time
from pathlib import Path
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix
from anton_maksym_divisors import build_divisors, table_hash, SCHEME

CACHE_VERSION = 'anton-maksym-certified-cache-v1'


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def mask_of(cell):
    result = 0
    for i in cell:
        result |= 1 << int(i)
    return result


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + f'.tmp-{os.getpid()}')
    try:
        with temp.open('w') as f:
            json.dump(value, f, separators=(',', ':'))
            f.write('\n'); f.flush(); os.fsync(f.fileno())
        os.replace(temp, path)
    finally:
        if temp.exists():
            temp.unlink()


def parse_cell(line, nvars):
    """Literal tuple/list, optionally with *only* np/numpy integer constructors.

    Handles NumPy 2 tuple output such as (np.uint8(3), np.uint8(8)); no eval.
    """
    if len(line) > 200000:
        raise ValueError('Cell line too long')
    def item(node):
        if isinstance(node, (ast.List, ast.Tuple)):
            return [item(x) for x in node.elts]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            v = item(node.operand)
            if type(v) is int:
                return -v
        if isinstance(node, ast.Call) and not node.keywords and len(node.args) == 1:
            f = node.func
            names = {'int8', 'int16', 'int32', 'int64', 'uint8', 'uint16', 'uint32', 'uint64', 'intp', 'uintp'}
            if (isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name)
                    and f.value.id in ('np', 'numpy') and f.attr in names):
                v = item(node.args[0])
                if type(v) is int:
                    return v
        raise ValueError('Only literal integer tuple/list entries are allowed')
    try:
        result = item(ast.parse(line, mode='eval').body)
    except (SyntaxError, RecursionError) as e:
        raise ValueError('Malformed cell') from e
    if not isinstance(result, list) or not result or any(type(x) is not int for x in result):
        raise ValueError('Expected a nonempty list/tuple of integers')
    if len(set(result)) != len(result) or any(i < 0 or i >= nvars for i in result):
        raise ValueError('Repeated/out-of-range divisor index')
    return tuple(sorted(result))


def read_cells(path, nvars):
    cells = []
    for lineno, line in enumerate(Path(path).read_text(encoding='utf-8-sig').splitlines(), 1):
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        try:
            cells.append(parse_cell(line, nvars))
        except ValueError as e:
            raise ValueError(f'{path}:{lineno}: {e}') from e
    if not cells:
        raise ValueError('Empty critical catalogue')
    return cells


def int_vector(values):
    """Clear denominators; no rounding in the returned exact vector."""
    values = [v if isinstance(v, Fraction) else Fraction(v) for v in values]
    den = math.lcm(*(v.denominator for v in values)) if values else 1
    out = [v.numerator * (den // v.denominator) for v in values]
    g = math.gcd(*out) if out else 0
    return tuple(v // g for v in out) if g else tuple(out)


def rational_proposals(values, nonnegative=False):
    if values is None:
        return
    vals = [float(v) for v in values]
    if not all(math.isfinite(v) for v in vals):
        return
    if nonnegative:
        vals = [max(0., v) for v in vals]
    seen = set()
    for limit in (1, 1000, 1000000, 1000000000, None):
        q = [Fraction(v) if limit is None else Fraction(v).limit_denominator(limit) for v in vals]
        p = int_vector(q)
        if p not in seen:
            seen.add(p)
            yield p


def lp(*args, method='highs', **kwargs):
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore', message='Unrecognized options detected.*', category=OptimizeWarning)
        return linprog(*args, method=method, options={'threads': 1}, **kwargs)


class Geometry:
    def __init__(self, n, prepare_cycles=True):
        if n not in (6, 7, 8, 9):
            raise ValueError('Supported N: 6, 7, 8, 9')
        self.n = n
        self.divisors, self.complements, self.index = build_divisors(n)
        self.d = len(self.divisors)
        # Same curve encounter order as the original Sage Subsets loops.
        curves, seen = [], set()
        def subs(items):
            return (s for k in range(len(items)+1) for s in combinations(items, k))
        for side in self.divisors:
            compl = tuple(i for i in range(n-1) if i not in side)
            for a in subs(side[:-1]):
                if not a: continue
                b = tuple(i for i in side if i not in a)
                for c in subs(compl):
                    if not c: continue
                    d = tuple(i for i in compl + (n-1,) if i not in c)
                    curve = tuple(sorted((a, b, c, d)))
                    if curve not in seen:
                        seen.add(curve); curves.append(curve)
        self.curves = tuple(curves)
        rows = []
        for a,b,c,d in curves:
            row = Counter()
            for side in (a+b, a+c, a+d):
                row[self.index[tuple(sorted(side))]] -= 1
            for side in (a,b,c,d):
                if len(side) >= 2:
                    row[self.index[side]] += 1
            rows.append(tuple(sorted((i, int(v)) for i,v in row.items() if v)))
        self.rows = tuple(rows)
        self.max_row_l1 = max(sum(abs(v) for i,v in row) for row in self.rows)
        self.manifest = {'version':CACHE_VERSION, 'N':n, 'scheme':SCHEME,
                         'divisor_sha256':table_hash(n), 'matrix_sha256':digest(self.rows)}
        ri,ci,vs = [],[],[]
        for r,row in enumerate(rows):
            for c,v in row:
                ri.append(r);ci.append(c);vs.append(v)
        self.M = csr_matrix((np.array(vs,dtype=np.int64),(ri,ci)), shape=(len(rows),self.d))
        self.Mf = self.M.astype(float)
        self.K = None
        self.Kf = None
        self.sage_K = None
        self._cycles = None
        self.all_cycles = 0
        self.negative = {}
        for j,row in enumerate(rows):
            self.negative.setdefault(mask_of(i for i,v in row if v<0), j)
        groups = {}
        for s in self.negative:
            groups.setdefault(s.bit_count(),set()).add(s)
        self.negative_groups = {k:frozenset(v) for k,v in groups.items()}
        if prepare_cycles:
            self.prepare_cycles()

    def prepare_kernel(self, backend='sage'):
        if self.K is not None: return
        if backend == 'sage':
            import sage.all
            from sage.all import matrix, ZZ
            M = matrix(ZZ, self.M.shape[0], self.d,
                       {(r,c):v for r,row in enumerate(self.rows) for c,v in row})
            K = M.transpose().kernel().basis_matrix().transpose()
            if not (M*K).is_zero(): raise RuntimeError('Invalid kernel')
            self.K = tuple(tuple(int(v) for v in row) for row in K.rows())
            self.sage_K = K
        elif backend == 'sympy':
            import sympy
            M = sympy.MutableSparseMatrix(self.M.shape[0], self.d,
                        {(r,c):v for r,row in enumerate(self.rows) for c,v in row})
            cols = [int_vector(v) for v in M.nullspace()]
            self.K = tuple(tuple(col[i] for col in cols) for i in range(self.d))
        else:
            raise ValueError('Unknown exact-kernel backend')
        self.Kf = np.asarray(self.K, dtype=float)

    def prepare_cycles(self):
        if self._cycles is not None: return
        orders = [(0,)+p for p in permutations(range(1,self.n)) if p[0]<p[-1]]
        result=[]
        for side in self.divisors:
            members=set(side)
            m=0
            for j,p in enumerate(orders):
                if sum((p[i] in members)!=(p[(i+1)%self.n] in members) for i in range(self.n))<=4:
                    m |= 1<<j
            result.append(m)
        self._cycles=tuple(result)
        self.all_cycles=(1<<len(orders))-1

    def cyclic(self, cell):
        self.prepare_cycles()
        m=self.all_cycles
        for i in cell:
            m &= self._cycles[int(i)]
            if not m: return False
        return True

    def row_contradiction(self, cell):
        bits=[1<<int(i) for i in cell]
        h=mask_of(cell)
        for k,supports in self.negative_groups.items():
            if k>len(bits): continue
            if math.comb(len(bits),k)<len(supports):
                for c in combinations(bits,k):
                    s=sum(c)
                    if s in supports: return self.negative[s]
            else:
                for s in supports:
                    if s & h == s: return self.negative[s]
        return None

    def valid_point(self, point, cell=()):
        if len(point)!=self.d or any(type(v) is not int or v<0 for v in point): return False
        if any(point[int(i)]!=0 for i in cell): return False
        maximum=max(point,default=0)
        # Sparse arithmetic is exact when the row sums provably cannot overflow.
        if maximum*self.max_row_l1 < (1<<62):
            return bool(np.all(self.M.dot(np.array(point,dtype=np.int64))<=-1))
        return all(sum(v*point[i] for i,v in row)<=-1 for row in self.rows)

    def primal_certificate(self, proposal, cell):
        if proposal is None or len(proposal)!=self.d: return None
        vals=list(proposal)
        for i in cell: vals[int(i)]=0
        # Strict inequalities permit rounding AFTER scaling; exact checks decide.
        # This usually gives small integer witnesses instead of huge common
        # denominators of unrelated floating-point rational reconstructions.
        vals=[max(0.,float(v)) for v in vals]
        if not all(math.isfinite(v) for v in vals): return None
        # Batch the common rounding path, while checking the ORIGINAL integer
        # matrix. The L1 bound proves every int64 row accumulation is safe.
        # Large proposals still take the arbitrary-precision path below.
        numeric=np.asarray(vals,dtype=np.float64)
        for scale in (1,8,64,1024):
            rounded=np.rint(numeric*scale)
            largest=float(rounded.max(initial=0.))
            if np.isfinite(largest) and largest < (1<<62):
                candidate=rounded.astype(np.int64)
                common=int(np.gcd.reduce(candidate,initial=0))
                if common:candidate//=common
                maximum=int(candidate.max(initial=0))
                if maximum*self.max_row_l1 < (1<<62):
                    if bool(np.all(self.M.dot(candidate)<=-1)):
                        return tuple(map(int,candidate))
                    continue
            scaled=[v*scale for v in vals]
            if not all(math.isfinite(v) for v in scaled): continue
            p=tuple(int(round(v)) for v in scaled)
            common=math.gcd(*p)
            if common:p=tuple(v//common for v in p)
            if self.valid_point(p,cell): return p
        for p in rational_proposals(vals,nonnegative=True):
            if self.valid_point(p,cell): return p
        return None

    def valid_farkas(self, weights, cell):
        if len(weights)!=len(self.rows) or any(type(v) is not int or v<0 for v in weights) or not any(weights): return False
        totals=[0]*self.d
        for w,row in zip(weights,self.rows):
            if w:
                for i,v in row: totals[i]+=w*v
        selected=set(cell)
        return all(v>=0 for i,v in enumerate(totals) if i not in selected)

    def dual_certificate(self, cell, method='highs'):
        free=[i for i in range(self.d) if i not in set(cell)]
        res=lp(np.zeros(len(self.rows)), A_ub=-self.Mf[:,free].T,
               b_ub=np.zeros(len(free)), A_eq=np.ones((1,len(self.rows))), b_eq=[1.], bounds=(0,None), method=method)
        for p in rational_proposals(getattr(res,'x',None),nonnegative=True):
            if self.valid_farkas(p,cell): return p
        return None

    def exact_relation(self, cell):
        """A nonzero integer relation among selected K rows, or None."""
        selected=[self.K[int(i)] for i in cell]
        if not selected: return None
        try:
            import sage.all
            from sage.all import matrix, QQ
        except ImportError:
            import sympy
            ns=sympy.Matrix(selected).T.nullspace()
            relation=ns[0] if ns else None
        else:
            A=matrix(QQ,selected)
            ns=A.left_kernel().basis()
            relation=ns[0] if ns else None
        return int_vector(Fraction(str(x)) for x in relation) if relation is not None else None

    def rank_independent(self, cell, exact=False):
        if not cell: return True
        if len(cell)>len(self.K[0]): return False
        if not exact:
            return np.linalg.matrix_rank(self.Kf[np.asarray(cell,dtype=np.intp),:])==len(cell)
        # C-backed modular rank in Sage; possible deficiency is not a proof.
        try:
            from sage.all import matrix, GF
        except ImportError:
            return self.exact_relation(cell) is None
        A=matrix(GF(1000003), [self.K[int(i)] for i in cell])
        if A.rank()==len(cell): return True
        return self.exact_relation(cell) is None


def exact_lp_point(nvars, inequalities, equalities=(), lower_bounds=None):
    """Exact Sage/PPL feasibility; returns rational values or None for infeasible."""
    import sage.all
    from sage.all import QQ
    from sage.numerical.backends.generic_backend import get_solver
    from sage.numerical.mip import MIPSolverException
    backend=get_solver(solver='PPL')
    lower_bounds=[0]*nvars if lower_bounds is None else lower_bounds
    for i in range(nvars): backend.add_variable(lower_bound=lower_bounds[i])
    backend.set_objective([0]*nvars)
    for row,rhs in inequalities:
        backend.add_linear_constraint([(int(i),QQ(v)) for i,v in row], None, QQ(rhs))
    for row,rhs in equalities:
        backend.add_linear_constraint([(int(i),QQ(v)) for i,v in row], QQ(rhs), QQ(rhs))
    try: backend.solve()
    except MIPSolverException as e:
        msg=str(e).strip().lower()
        if msg in ('ppl : there is no feasible solution','ppl: there is no feasible solution'): return None
        raise RuntimeError('Exact LP did not decide feasibility') from e
    return [Fraction(str(backend.get_variable_value(i))) for i in range(nvars)]


def validate_critical(g, cell, *, allow_rank=True):
    """Return an exact certificate or a disproving feasible point; never guess."""
    cell=tuple(int(i) for i in cell)
    r=g.row_contradiction(cell)
    if r is not None: return {'cell':list(cell),'kind':'row','row':r}
    if allow_rank:
        relation=g.exact_relation(cell)
        if relation is not None:
            return {'cell':list(cell),'kind':'rank','relation':list(relation)}
    bounds=[(0,0) if i in cell else (0,None) for i in range(g.d)]
    res=lp(np.zeros(g.d), A_ub=g.Mf, b_ub=-np.ones(len(g.rows)), bounds=bounds)
    return certify_complementary(g, cell, getattr(res, 'x', None), alternate_dual=not allow_rank)


def certify_complementary(g, cell, proposal, *, alternate_dual=True):
    """Recover an exact alternative after solving the full complementary model."""
    p=g.primal_certificate(proposal,cell)
    if p is not None: return {'cell':list(cell),'kind':'NOT_CRITICAL','point':list(p)}
    row=g.row_contradiction(cell)
    if row is not None:
        return {'cell':list(cell),'kind':'farkas','weights':[[int(row),1]]}
    y=g.dual_certificate(cell)
    if y is None and alternate_dual:
        # A different dual solution may yield a much smaller integer certificate.
        y=g.dual_certificate(cell, method='highs-ipm')
    if y is not None:
        return {'cell':list(cell),'kind':'farkas','weights':[[i,v] for i,v in enumerate(y) if v]}
    # Exact fallback solves for a positive certificate, not merely a status.
    selected=set(cell); free=[i for i in range(g.d) if i not in selected]
    ren={i:j for j,i in enumerate(free)}
    q=exact_lp_point(len(free), [([(ren[i],v) for i,v in row if i in ren],-1) for row in g.rows])
    if q is not None:
        v=[Fraction(0)]*g.d
        for i,x in zip(free,q): v[i]=x
        p=int_vector(v)
        if not g.valid_point(p,cell): raise RuntimeError('Bad exact primal certificate')
        return {'cell':list(cell),'kind':'NOT_CRITICAL','point':list(p)}
    dual_rows=[([(r,-dict(row).get(i,0)) for r,row in enumerate(g.rows) if dict(row).get(i,0)],0) for i in free]
    yq=exact_lp_point(len(g.rows),dual_rows,[(list(enumerate([1]*len(g.rows))),1)])
    if yq is None: raise RuntimeError('Primal and certificate both reported infeasible')
    y=int_vector(yq)
    if not g.valid_farkas(y,cell): raise RuntimeError('Bad exact dual certificate')
    return {'cell':list(cell),'kind':'farkas','weights':[[i,v] for i,v in enumerate(y) if v]}


def verify_critical(g, record):
    """Recheck a saved certificate using integer arithmetic and exact K."""
    cell=record['cell']
    if not cell or len(set(cell))!=len(cell) or any(type(i) is not int or not 0<=i<g.d for i in cell): return False
    kind=record['kind']
    if kind=='row':
        r=record.get('row')
        if type(r) is not int or not 0<=r<len(g.rows): return False
        selected=set(cell)
        return all(i in selected or v>=0 for i,v in g.rows[r])
    if kind=='rank':
        rel=record['relation']
        return (len(rel)==len(cell) and all(type(x) is int for x in rel) and any(rel)
                and all(sum(a*g.K[i][j] for a,i in zip(rel,cell))==0 for j in range(len(g.K[0]))))
    if kind=='farkas':
        y=[0]*len(g.rows); seen=set()
        for i,v in record['weights']:
            if type(i) is not int or not 0<=i<len(y) or i in seen: return False
            seen.add(i); y[i]=v
        return g.valid_farkas(y,cell)
    return False


class SuccessfulLPCache:
    """Inverted zero-set index: query intersects k bitsets, not W witnesses.

    Entries must be exact integer-checked feasible vectors. A hit proves ONLY
    the complementary LP, never the independent-rank condition.
    """
    def __init__(self, g, capacity=512):
        self.g=g; self.capacity=int(capacity)
        self.points=[None]*self.capacity
        self.zero_masks=[0]*self.capacity
        self.postings=[0]*g.d
        self.live=0; self.next=0
        self.hits=0; self.insertions=0
        self.clock=0; self.last=None
        self.retention=True
        self.uses=[0]*self.capacity; self.stamps=[0]*self.capacity

    def find(self, cell):
        possible=self.live
        for i in cell:
            possible &= self.postings[int(i)]
            if not possible: return None
        if not possible: return None
        j=self.last if self.last is not None and possible & (1<<self.last) else (possible & -possible).bit_length()-1
        self.clock+=1; self.stamps[j]=self.clock; self.uses[j]+=1; self.last=j
        self.hits+=1
        return self.points[j]

    def add(self, point):
        if self.capacity<=0: return
        point=tuple(point)
        if not self.g.valid_point(point): raise ValueError('Unverified LP point rejected by cache')
        self._add_verified(point)

    def _remove(self,j):
        bit=1<<j
        for i in indices(self.zero_masks[j]):self.postings[i]&=~bit
        self.live&=~bit; self.points[j]=None; self.zero_masks[j]=0
        self.uses[j]=0; self.stamps[j]=0
        if self.last==j:self.last=None

    def _add_verified(self,point):
        """Internal boundary: callers have already checked the full integer M.

        External/load insertion MUST use add(), which verifies once. The
        cache trusts only this process's certificate producers, never disk.
        """
        if self.capacity<=0:return
        point=tuple(point)
        z=mask_of(i for i,v in enumerate(point) if v==0)
        # Existing larger zero-set certificates dominate this witness.
        possible=self.live
        for i in indices(z):possible&=self.postings[i]
        if possible:return
        # Keep an antichain of useful zero sets. A new superset covers every
        # complementary-LP query served by a dominated old witness.
        if self.retention:
            for j in list(indices(self.live)):
                if self.zero_masks[j]&z==self.zero_masks[j]:self._remove(j)
        free=((1<<self.capacity)-1)&~self.live
        if not self.retention:
            j=self.next;self._remove(j)
        elif free:j=(free&-free).bit_length()-1
        else:
            # Bounded LFU with aging retains useful broad witnesses; recency
            # breaks ties. Aging prevents an early hot point living forever.
            if self.clock and self.clock%max(64,self.capacity)==0:
                self.uses=[u//2 for u in self.uses]
            j=min(range(self.capacity),key=lambda q:(self.uses[q],self.zero_masks[q].bit_count(),self.stamps[q]))
            self._remove(j)
        self.next=(j+1)%self.capacity;self.last=j
        self.clock+=1;self.stamps[j]=self.clock
        bit=1<<j
        self.zero_masks[j]=z; self.points[j]=point; self.live |= bit
        for i in indices(z): self.postings[i] |= bit
        self.insertions+=1

    def dump(self):
        return [list(p) for p in self.points if p is not None]

    def load(self, points):
        for p in points: self.add(p)


class CriticalCache:
    """Exact membership in the verified finite catalogue of canonical cells.

    A miss is definitively False under the project's stated predicate.  No
    row/rank/LP heuristic, subset closure, or unverified orbit image changes
    the classification.  Callers must supply canonical candidate cells.
    """
    def __init__(self, canonical_cells=(), masks=(), subset_budget=64):
        # `masks` and `subset_budget` are accepted for source compatibility,
        # but deliberately do not participate in the critical predicate.
        self.exact=frozenset(mask_of(c) for c in canonical_cells)
        self.groups={}
        self.budget=0

    def hit(self, cell, canonical=True):
        return mask_of(cell) in self.exact


def expand_catalogue(g, cells, limit=250000):
    """Full S_N relabeling up to a memory cap; any partial prefix is safe."""
    found=set()
    if limit==0: return found
    # Favor small subcells; omit row-covered seeds, already caught universally.
    for cell in sorted(set(map(tuple,cells)), key=lambda c:(len(c),c)):
        if g.row_contradiction(cell) is not None: continue
        for p in permutations(range(g.n)):
            mapped=mask_of(g.index[tuple(sorted(p[v] for v in g.divisors[i]))] for i in cell)
            found.add(mapped)
            if limit>0 and len(found)>=limit: return found
    return found


class ComplementLP:
    def __init__(self,g,backend='scipy'):
        self.g=g; self.backend=backend; self.previous=set(); self.highs=None
        if backend=='highspy':
            import highspy
            self.hs=highspy
            h=highspy.Highs(); self.highs=h
            self._check(h.setOptionValue('output_flag',False))
            self._check(h.setOptionValue('threads',1))
            self._check(h.addVars(g.d,np.zeros(g.d),np.full(g.d,highspy.kHighsInf)))
            M=g.Mf.tocsr()
            self._check(h.addRows(M.shape[0],np.full(M.shape[0],-highspy.kHighsInf),
                -np.ones(M.shape[0]),len(M.data),M.indptr.astype(np.int32),M.indices.astype(np.int32),M.data))
        elif backend!='scipy': raise ValueError('Unknown LP backend')

    def _check(self,status):
        if status==self.hs.HighsStatus.kError: raise RuntimeError('HiGHS API call failed')

    def solve(self,cell):
        g=self.g; selected=set(cell)
        if self.highs is None:
            res=lp(np.zeros(g.d),A_ub=g.Mf,b_ub=-np.ones(len(g.rows)),
                bounds=[(0,0) if i in selected else (0,None) for i in range(g.d)])
            return res.status,getattr(res,'x',None),res.message
        changed=sorted(selected.symmetric_difference(self.previous))
        if changed:
            self._check(self.highs.changeColsBounds(len(changed),np.array(changed,dtype=np.int32),
                 np.zeros(len(changed)),np.array([0. if i in selected else self.hs.kHighsInf for i in changed])))
        self.previous=selected
        self._check(self.highs.run())
        status=self.highs.getModelStatus()
        if status==self.hs.HighsModelStatus.kOptimal:
            return 0,list(self.highs.getSolution().col_value),str(status)
        if status==self.hs.HighsModelStatus.kInfeasible: return 2,None,str(status)
        return 4,None,str(status)


class Oracle:
    def __init__(self,g,criticals=None,witness_capacity=512,lp_mode='numerical',rank_mode='numerical',backend='scipy'):
        self.g=g; self.criticals=criticals or CriticalCache()
        self.witnesses=SuccessfulLPCache(g,witness_capacity)
        self.lp_mode=lp_mode; self.rank_mode=rank_mode
        self.model=ComplementLP(g,backend)
        self.stats=Counter(); self.new_certificates=[]
        self.support_cache=OrderedDict(); self.support_cache_limit=20000
        self.support_model=None;self.persistent_support=False;self.support_disabled=False

    def critical(self,cell):
        """Return exact catalogue membership; do not infer from LP/rank tests."""
        cell=tuple(map(int,cell)); self.stats['critical_calls']+=1
        hit=self.criticals.hit(cell)
        self.stats['critical_catalogue' if hit else 'critical_catalogue_miss']+=1
        return hit

    def _support_certificate(self,P,T,proposal):
        if proposal is None: return None
        # Direct solver uses a=1+u for required parent coefficients.
        v=list(proposal)
        for j in range(len(P)): v[j]+=1
        for ints in rational_proposals(v,nonnegative=True):
            if not all(ints[j]>0 for j in range(len(P))): continue
            if all(sum(a*self.g.K[i][j] for a,i in zip(ints,P+T))==0 for j in range(len(self.g.K[0]))):
                return mask_of(T[j] for j,x in enumerate(ints[len(P):]) if x)
        return None

    def support(self,P,T,previous_needed=None):
        """Return (supports_PBD, exact required-child mask or None).

        The independent-parent invariant gives equivalence with original RREF.
        Direct equations are also well-defined for dependent parents.
        """
        P=tuple(map(int,P)); T=tuple(map(int,T)); U=P+T
        self.stats['support_calls']+=1
        if not P: return True,0
        tmask=mask_of(T)
        if previous_needed is not None and previous_needed & tmask==previous_needed:
            self.stats['support_witness_hit']+=1; return True,previous_needed
        if P in self.support_cache:
            needed=self.support_cache[P]
            if needed & tmask==needed:
                self.support_cache.move_to_end(P)
                self.stats['support_witness_hit']+=1; return True,needed
        self.stats['support_lp_calls']+=1
        A=self.g.Kf[np.array(U,dtype=np.intp),:].T
        rhs=-self.g.Kf[np.array(P,dtype=np.intp),:].sum(axis=0)
        started=time.perf_counter();res=None
        if self.persistent_support and not self.support_disabled:
            try:
                if self.support_model is None:
                    from support_lp import PersistentSupportLP
                    self.support_model=PersistentSupportLP(self.g)
                    self.stats['support_model_builds']+=1
                res=self.support_model.solve(P,T)
                self.stats['support_persistent_calls']+=1
            except Exception as error:
                self.support_disabled=True;self.stats['support_persistent_errors']+=1
                import sys
                print(f'Persistent support LP disabled: {error}; using original support LP',file=sys.stderr,flush=True)
        if res is None:
            res=lp(np.zeros(len(U)),A_eq=A,b_eq=rhs,bounds=(0,None))
            self.stats['support_scipy_calls']+=1
        self.stats['support_solver_seconds']+=time.perf_counter()-started
        if res.status==0:
            needed=self._support_certificate(P,T,res.x)
            if needed is not None:
                self.support_cache[P]=needed;self.support_cache.move_to_end(P)
                while len(self.support_cache)>self.support_cache_limit: self.support_cache.popitem(last=False)
                self.stats['support_verified_feasible']+=1
                return True,needed
            if self.lp_mode=='numerical':
                self.stats['support_uncached_numerical_feasible']+=1; return True,None
        elif res.status==2:
            if self.lp_mode=='numerical':
                self.stats['support_numerical_dead']+=1; return False,None
            # Small separator: K_U z >= 0 and sum(K_P) z >= 1.
            sep=lp(np.zeros(self.g.Kf.shape[1]),A_ub=np.vstack((-A.T,rhs)),
                   b_ub=np.r_[np.zeros(len(U)),-1.],bounds=(None,None))
            for z in rational_proposals(getattr(sep,'x',None)):
                dot=[sum(v*w for v,w in zip(self.g.K[i],z)) for i in U]
                if all(v>=0 for v in dot) and sum(dot[:len(P)])>0:
                    self.stats['support_verified_dead']+=1; return False,None
        else:
            raise RuntimeError(f'Support LP status {res.status}: {res.message}; parent NOT classified')
        self.stats['support_exact_fallback']+=1
        eq=[([(j,self.g.K[i][r]) for j,i in enumerate(U) if self.g.K[i][r]],0)
            for r in range(len(self.g.K[0]))]
        q=exact_lp_point(len(U),[],eq,[1]*len(P)+[0]*len(T))
        if q is None: return False,None
        vec=int_vector(q)
        if not all(vec[j]>0 for j in range(len(P))) or any(v<0 for v in vec):
            raise RuntimeError('Invalid exact support witness')
        if any(sum(v*self.g.K[i][r] for v,i in zip(vec,U)) for r in range(len(self.g.K[0]))):
            raise RuntimeError('Invalid exact support equation')
        needed=mask_of(T[j] for j,x in enumerate(vec[len(P):]) if x)
        self.support_cache[P]=needed; self.support_cache.move_to_end(P)
        while len(self.support_cache)>self.support_cache_limit: self.support_cache.popitem(last=False)
        return True,needed
