import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"code"))
from anton_cache_core import Geometry, mask_of
from support_proofs import Prover, masks, positive_on_parent


class TestAlternatives(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g = Geometry(8, prepare_cycles=False)
        cls.g.prepare_kernel("sympy")
        cls.prover = Prover(cls.g)

    def verify_dead(self, p, t, z):
        negative, positive = masks(self.g.K,z)
        self.assertEqual(negative & (mask_of(p)|t),0)
        self.assertNotEqual(positive & mask_of(p),0)

    def test_historical_wave_one(self):
        p = (60,61,63,68,69,82,85,86)
        t = int("36d9dfbb9800cf40edff0c3fd87f83",16)
        self.verify_dead(p,t,self.prover.separator(p,t))

    def test_childless_singleton(self):
        ok,z = self.prover.childless((0,))
        self.assertFalse(ok)
        self.verify_dead((0,),0,z)

    def test_childless_positive_proper_subset(self):
        p = (0,66,67,71,73,75,78,79,80,82,84)
        ok,a = self.prover.childless(p)
        self.assertTrue(ok)
        self.assertTrue(positive_on_parent(self.g.K,p,a))
        larger = tuple(sorted((*p,1)))
        ok,z = self.prover.childless(larger)
        self.assertFalse(ok)
        self.verify_dead(larger,0,z)


if __name__=="__main__":
    unittest.main()
