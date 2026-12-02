"""Anton's supports_PBD on the union of the parent and surviving extensions."""
from collections import deque

import numpy as np
from anton_cache_core import exact_lp_point, int_vector, lp, mask_of, rational_proposals
from support_proofs import masks

FORMAT = 'unanchored-integer-alternatives-v1'


def positive_subset(K, cell, coefficients):
    if len(coefficients) != len(cell) or not any(coefficients):
        return False
    if any(type(x) is not int or x < 0 for x in coefficients):
        return False
    terms = [(x, K[i]) for i, x in zip(cell, coefficients) if x]
    return all(sum(x * row[j] for x, row in terms) == 0 for j in range(len(K[0])))


class UnanchoredSupport:
    def __init__(self, g, persistent):
        self.g = g
        self.recent = deque(maxlen=64)
        self.model = None
        if persistent:
            from support_lp import PersistentSupportLP
            self.model = PersistentSupportLP(g, unanchored=True)

    def decide(self, parent, extras, previous=None):
        """Return feasibility, the used extension mask, and the integer proof."""
        if extras and previous is not None and previous & mask_of(extras) == previous:
            return True, previous, None
        cells = parent + extras
        if not cells:
            return False, None, [0] * len(self.g.K[0])
        union = mask_of(cells)
        for positive, z in self.recent:
            if union & positive == union:
                return False, None, z

        K = self.g.K
        A = self.g.Kf[list(cells)].T
        if self.model is None:
            guess = lp(np.zeros(len(cells)), A_eq=np.vstack((A, np.ones(len(cells)))),
                       b_eq=np.r_[np.zeros(len(A)), 1.], bounds=(0, None))
        else:
            guess = self.model.solve(parent, extras)
        if guess.x is not None:
            # Simplex leaves most coefficients zero. Reconstruct only the nonzeros.
            nz = np.flatnonzero(guess.x > 0)
            subcell = [cells[i] for i in nz]
            for a in rational_proposals(guess.x[nz], nonnegative=True):
                if positive_subset(K, subcell, a):
                    full = [0] * len(cells)
                    for i, v in zip(nz, a):
                        full[i] = v
                    return True, mask_of(i for i, v in zip(extras, full[len(parent):]) if v), full

        # Gordan's alternative: K_i z >= 1 for EVERY i in the tested union.
        def certified(z):
            _, positive = masks(K, z)
            if union & positive != union:
                return False
            self.recent.appendleft((positive, z))
            return True
        sep = lp(np.zeros(len(A)), A_ub=-A.T, b_ub=-np.ones(len(cells)), bounds=(None, None))
        for z in rational_proposals(sep.x):
            if certified(z):
                return False, None, z
        eq = [([(j, K[i][r]) for j, i in enumerate(cells) if K[i][r]], 0)
              for r in range(len(A))]
        eq.append((list(enumerate([1] * len(cells))), 1))
        q = exact_lp_point(len(cells), [], eq)
        if q is not None:
            a = int_vector(q)
            if positive_subset(K, cells, a):
                return True, mask_of(i for i, v in zip(extras, a[len(parent):]) if v), a
            raise RuntimeError('Invalid exact nonzero support')
        inequalities = [([(j, -v) for j, v in enumerate(K[i]) if v], -1) for i in cells]
        q = exact_lp_point(len(A), inequalities, lower_bounds=[None] * len(A))
        if q is not None and certified(z := int_vector(q)):
            return False, None, z
        raise RuntimeError(f'No verified unanchored alternative for {cells}')
