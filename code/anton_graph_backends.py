"""Colored incidence-graph adapters for the Anton divisor convention.

Every point has one color; every block (including both sides of every split)
has a second color. The point N-1 is freely permutable. It is distinguished
only by the divisor indexing convention. Input cells have distinct divisors.
"""
from __future__ import annotations

from decimal import Decimal
from importlib import metadata
import math


def package_version(name):
    try:
        return metadata.version(name)
    except metadata.PackageNotFoundError:
        return "unknown"


class CellGraphBackend:
    def __init__(self, geometry, backend):
        if backend not in ("bliss", "pynauty"):
            raise ValueError("Expected bliss or pynauty")
        self.n = int(geometry.n)
        if not 6 <= self.n <= 9:
            raise ValueError("This adapter is restricted to N=6..9")
        self.backend = backend
        self.divisors = tuple(tuple(map(int, b)) for b in geometry.divisors)
        self.complements = tuple(tuple(map(int, b)) for b in geometry.complements)
        self.index = geometry.index
        self.factorial = math.factorial(self.n)
        if backend == "pynauty":
            import pynauty
            self.nauty = pynauty
        else:
            from sage.graphs.graph import Graph
            self.Graph = Graph

    def graph(self, cell):
        total = self.n + 2 * len(cell)
        adjacency = {i: [] for i in range(total)}
        for j, divisor in enumerate(cell):
            i = int(divisor)
            for side_id, side in enumerate((self.divisors[i], self.complements[i])):
                block = self.n + 2*j + side_id
                adjacency[block] = list(side)
                for point in side:
                    adjacency[point].append(block)
        partition = [list(range(self.n)), list(range(self.n, total))]
        if self.backend == "pynauty":
            return self.nauty.Graph(
                total, directed=False, adjacency_dict=adjacency,
                vertex_coloring=[set(part) for part in partition]), partition
        return self.Graph(adjacency, format="dict_of_lists",
                          loops=False, multiedges=False), partition

    def canonical(self, cell):
        if not len(cell):
            return ()
        graph, partition = self.graph(cell)
        if self.backend == "pynauty":
            # nauty lab[new_label] = old_vertex. Invert its restriction
            # to point vertices; canon_label is not an old->new map.
            labeling = self.nauty.canon_label(graph)
            point_order = [int(v) for v in labeling if v < self.n]
        else:
            _, certificate = graph.canonical_label(
                partition=partition, certificate=True, algorithm="bliss")
            point_order = sorted(range(self.n), key=certificate.__getitem__)
        permutation = [0] * self.n
        for new, old in enumerate(point_order):
            permutation[old] = new
        # geometry.index accepts both complementary sides of each split.
        return tuple(sorted(
            self.index[tuple(sorted(permutation[v] for v in self.divisors[int(i)]))]
            for i in cell))

    def weight(self, cell):
        if not len(cell):
            return 1
        graph, partition = self.graph(cell)
        if self.backend == "pynauty":
            _, mantissa, exponent, _, _ = self.nauty.autgrp(graph)
            value = Decimal(str(mantissa)) * (Decimal(10) ** int(exponent))
            order = int(value)
            if value != order:
                raise RuntimeError(f"Nonintegral nauty group order: {value}")
        else:
            order = int(graph.automorphism_group(
                partition=partition, algorithm="bliss",
                return_group=False, order=True))
        # With distinct blocks the point action is faithful, so |Aut| divides N!.
        if not 1 <= order <= self.factorial or self.factorial % order:
            raise RuntimeError(f"Invalid point automorphism order: {order}")
        return self.factorial // order


def install_backend(worker_class, backend):
    if backend == "sage":
        return
    original_init = worker_class.__init__

    def initialize(self, *args, **kwargs):
        original_init(self, *args, **kwargs)
        self._cell_graph_backend = CellGraphBackend(self.g, backend)

    def canonical(self, cell):
        return self._cell_graph_backend.canonical(cell)

    def weight(self, cell):
        return self._cell_graph_backend.weight(cell)

    worker_class.__init__ = initialize
    worker_class.canonical = canonical
    worker_class.weight = weight
