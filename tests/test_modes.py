import sys
import unittest
from pathlib import Path
from unittest.mock import patch

import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'code'))
from anton_cache_core import Geometry, Oracle, indices, lp, mask_of
from critical_proofs import FULL, CriticalClassifier, verify_row
from support_proofs import Prover, masks
from unanchored_support import UnanchoredSupport, positive_subset


class ModeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g = Geometry(8, prepare_cycles=False)
        cls.g.prepare_kernel('sympy')

    def test_full_model_is_called_even_for_repeats_and_row_contradictions(self):
        oracle = Oracle(self.g, backend='highspy')
        classifier = CriticalClassifier(oracle, FULL, {})
        many_row_cell = (8,14,16,45,49,53,75,112,113,114)
        with patch.object(oracle.model, 'solve', wraps=oracle.model.solve) as solve, \
             patch.object(self.g, 'exact_relation', side_effect=AssertionError('rank test')):
            for cell, expected in [((0,1,2),False), ((62,63,90),True), (many_row_cell,True),
                                   ((62,63,90),True), ((0,1,2),False)]:
                self.assertEqual(classifier.critical(cell), expected)
            self.assertEqual(solve.call_count, 5)
        self.assertEqual(oracle.stats['complement_lp_calls'], 5)
        for record in classifier.proofs:
            verify_row(self.g, record, record['cell'])
        self.assertGreater(len(classifier.proofs[1]['weights']), 1)

    def test_historical_wave_one_and_original_separator_lp(self):
        parent = (60,61,63,68,69,82,85,86)
        ext_mask = int('36d9dfbb9800cf40edff0c3fd87f83',16)
        extras = tuple(indices(ext_mask))
        neg,pos = masks(self.g.K, Prover(self.g).separator(parent,ext_mask))
        self.assertFalse(neg & (mask_of(parent)|ext_mask))
        self.assertTrue(pos & mask_of(parent))
        for persistent in (False, True):
            checker = UnanchoredSupport(self.g, persistent)
            for p,t in [(parent,extras), ((0,),()), ((),extras), ((0,), (1,)), (parent,extras)]:
                union = p+t
                # Anton's original LP is feasible exactly when this union is dead.
                original = lp(np.zeros(len(self.g.K[0])), A_ub=self.g.Kf[list(union)],
                              b_ub=-np.ones(len(union)), bounds=(None,None))
                self.assertIn(original.status, (0,2))
                ok,used,proof = checker.decide(p,t)
                self.assertEqual(ok, original.status==2)
                if ok:
                    self.assertTrue(positive_subset(self.g.K, union, proof))
                    self.assertEqual(used, mask_of(i for i,v in zip(t,proof[len(p):]) if v))
                else:
                    _,positive = masks(self.g.K, proof)
                    self.assertEqual(positive & mask_of(union), mask_of(union))

    def test_unanchored_childless_and_removed_witness(self):
        obj = UnanchoredSupport(self.g, True)
        base = (0,66,67,71,73,75,78,79,80,82,84)
        larger = base + (1,)
        ok, used, proof = obj.decide(larger, ())
        self.assertTrue(ok and positive_subset(self.g.K, larger, proof))
        self.assertEqual(0, used)
        self.assertFalse(Prover(self.g).childless(larger)[0])
        ok, used, _ = obj.decide(base[:1], base[1:])
        self.assertTrue(ok and used)
        self.assertTrue(obj.decide(base[:1], base[1:], used)[0])
        ok, _, z = obj.decide(base[:1], (), used)
        self.assertFalse(ok)
        self.assertTrue(masks(self.g.K,z)[1] & mask_of(base[:1]))


if __name__ == '__main__':
    unittest.main()
