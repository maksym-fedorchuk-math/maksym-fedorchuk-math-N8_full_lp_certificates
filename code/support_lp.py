"""Persistent kernel support LP with anchored bounds or unanchored unit normalization."""
import numpy as np
from scipy.sparse import csr_matrix
from types import SimpleNamespace


class PersistentSupportLP:
    def __init__(self,g,unanchored=False):
        self.unanchored=unanchored
        import highspy
        self.g=g;self.hs=highspy;self.highs=highspy.Highs()
        self.previous=set();self.parents=set()
        h=self.highs
        for name,value in [('output_flag',False),('threads',1),('solver','simplex')]:
            self._check(h.setOptionValue(name,value))
        self._check(h.addVars(g.d,np.zeros(g.d),np.zeros(g.d)))
        A=csr_matrix(g.Kf.T);n=A.shape[0]
        self._check(h.addRows(n,np.zeros(n),np.zeros(n),len(A.data),
            A.indptr.astype(np.int32),A.indices.astype(np.int32),A.data))

        if unanchored:
            self._check(h.addRow(1., 1., g.d, np.arange(g.d, dtype=np.int32), np.ones(g.d)))

    def _check(self,status):
        if status==self.hs.HighsStatus.kError:raise RuntimeError('Persistent support HiGHS API error')

    def solve(self,P,T):
        allowed=set(P)|set(T);parent=set() if self.unanchored else set(P)
        changed=sorted((allowed^self.previous)|(parent^self.parents))
        if changed:
            self._check(self.highs.changeColsBounds(len(changed),np.asarray(changed,dtype=np.int32),
                np.asarray([1. if i in parent else 0. for i in changed]),
                np.asarray([self.hs.kHighsInf if i in allowed else 0. for i in changed])))
        self.previous=allowed;self.parents=parent
        self._check(self.highs.run());status=self.highs.getModelStatus()
        if status==self.hs.HighsModelStatus.kOptimal:
            a=np.asarray(self.highs.getSolution().col_value)[np.asarray(P+T,dtype=np.intp)].copy()
            if not self.unanchored:a[:len(P)]-=1.
            return SimpleNamespace(status=0,x=a,message=str(status))
        if status==self.hs.HighsModelStatus.kInfeasible:
            return SimpleNamespace(status=2,x=None,message=str(status))
        raise RuntimeError('Unresolved persistent support status: '+str(status))
