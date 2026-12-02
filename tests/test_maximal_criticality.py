import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'code'))
from anton_cache_core import Geometry, verify_critical
from maximal_criticality import review_stage


class MaximalCriticalityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g = Geometry(8, prepare_cycles=False)

    def test_exact_outcomes_resume_and_invalid_proof(self):
        # Two test rows, with the N=8 matrix; only the post-stage decision is exercised.
        critical = [62,63,90]
        feasible = [0,1,2]
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            np.save(stage/'maximal.npy', np.array([critical,feasible], dtype=np.uint8))
            summary = {'size':4, 'counts':{'maximal':2}}
            with patch.object(self.g,'exact_relation',side_effect=AssertionError('rank shortcut')):
                self.assertEqual(review_stage(stage,summary,self.g), {'critical':1,'noncritical':1})
            path = stage/'maximal-criticality.jsonl'
            records = [json.loads(line) for line in path.read_text().splitlines()]
            self.assertTrue(verify_critical(self.g,records[0]))
            self.assertTrue(self.g.valid_point(records[1]['point'],feasible))
            self.assertEqual([r['row'] for r in records],[0,1])
            with patch('maximal_criticality.ComplementLP.solve',side_effect=AssertionError('unexpected solve')):
                self.assertEqual(review_stage(stage,summary,self.g), {'critical':1,'noncritical':1})
            first,second=path.read_bytes().splitlines(keepends=True)
            path.write_bytes(first+second[:25])
            self.assertEqual(review_stage(stage,summary,self.g), {'critical':1,'noncritical':1})
            records[0]['weights']=[]
            path.write_text(json.dumps(records[0])+'\n')
            with self.assertRaises(ValueError):
                review_stage(stage,summary,self.g)

    def test_parent_with_positive_support(self):
        cell = [0,66,67,71,73,75,78,79,80,82,84]
        self.g.prepare_kernel('sympy')
        from support_proofs import positive_on_parent
        self.assertTrue(positive_on_parent(self.g.K,cell,[3]+[1]*10))
        with tempfile.TemporaryDirectory() as tmp:
            stage=Path(tmp)
            np.save(stage/'maximal.npy',np.array([cell],dtype='u1'))
            with patch.object(self.g,'exact_relation',side_effect=AssertionError('rank shortcut')):
                reviewed=review_stage(stage,{'size':12,'counts':{'maximal':1}},self.g)
            self.assertEqual(reviewed,{'critical':1,'noncritical':0})


if __name__=='__main__':
    unittest.main()
