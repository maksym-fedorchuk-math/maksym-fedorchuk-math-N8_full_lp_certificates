"""Exact alternatives for the anchored LP and a crash-safe per-size proof archive."""
import json
import sqlite3
import zlib
from collections import deque
from pathlib import Path

import numpy as np
from anton_cache_core import atomic_json, digest, exact_lp_point, indices, int_vector, lp, mask_of, rational_proposals
from storage import syncdir

FORMAT = "anchored-integer-alternatives-v1"


def masks(K, z):
    if len(z) != len(K[0]) or any(type(x) is not int for x in z):
        raise ValueError("Invalid integer separator")
    negative = positive = 0
    terms = [(j, x) for j, x in enumerate(z) if x]
    for i, row in enumerate(K):
        value = sum(row[j] * x for j, x in terms)
        if value < 0:
            negative |= 1 << i
        elif value > 0:
            positive |= 1 << i
    return negative, positive


def positive_on_parent(K, parent, coefs):
    return (len(coefs) == len(parent) and all(type(x) is int and x > 0 for x in coefs)
            and all(sum(x * K[i][j] for i, x in zip(parent, coefs)) == 0 for j in range(len(K[0]))))


class Prover:
    def __init__(self, geometry):
        self.g = geometry
        self.recent = deque(maxlen=64)

    def separator(self, parent, extras):
        p = mask_of(parent)
        u = p | extras
        for negative, positive, z in self.recent:
            if not negative & u and positive & p:
                return z
        K = self.g.K
        rows = [K[i] for i in indices(u)]
        rows.append(tuple(sum(K[i][j] for i in parent) for j in range(len(K[0]))))
        rhs = [0] * (len(rows)-1) + [-1]
        guess = lp(np.zeros(len(K[0])), A_ub=-np.asarray(rows, dtype=float), b_ub=rhs, bounds=(None,None))
        def verified(z):
            negative, positive = masks(K, z)
            if negative & u or not positive & p:
                return False
            self.recent.appendleft((negative, positive, z))
            return True
        for z in rational_proposals(guess.x):
            if verified(z):
                return z
        inequalities = [([(j,-x) for j,x in enumerate(row) if x], b) for row,b in zip(rows,rhs)]
        q = exact_lp_point(len(K[0]), inequalities, lower_bounds=[None]*len(K[0]))
        if q is not None:
            z = int_vector(q)
            if verified(z):
                return z
        raise RuntimeError(f"No verified Farkas separator for parent {parent}, T={extras:x}; wave halted")

    def childless(self, parent):
        # Solve for a=1+u. Numerical results only propose exact alternatives.
        K = self.g.K
        rows = self.g.Kf[list(parent), :].T
        guess = lp(np.zeros(len(parent)), A_eq=rows, b_eq=-rows.sum(axis=1), bounds=(0,None))
        if guess.x is not None:
            for a in rational_proposals(guess.x + 1):
                if positive_on_parent(K, parent, a):
                    return True, a
        if guess.status == 2:
            return False, self.separator(parent, 0)
        eq = [([(k,K[i][j]) for k,i in enumerate(parent) if K[i][j]],0) for j in range(len(K[0]))]
        q = exact_lp_point(len(parent), [], eq, [1]*len(parent))
        if q is None:
            return False, self.separator(parent, 0)
        a = int_vector(q)
        if not positive_on_parent(K, parent, a):
            raise RuntimeError("Invalid exact childless witness")
        return True, a


def save_geometry(root, g, proof_format=FORMAT):
    path = Path(root) / "support-proofs" / "geometry.json"
    record = {"format":proof_format,"geometry":g.manifest,"K":g.K}
    if path.exists():
        if digest(json.loads(path.read_text())) != digest(record):
            raise ValueError("Saved certificate kernel differs")
    else:
        atomic_json(path, record)
        syncdir(path.parent)
        syncdir(path.parent.parent)


def archive_path(root, k):
    return Path(root) / "support-proofs" / f"parents-{k:03d}.sqlite"


def pack(records):
    if not records:
        return np.empty(0, dtype=np.uint8)
    data = json.dumps(records, separators=(",",":")).encode()
    return np.frombuffer(zlib.compress(data, 1), dtype=np.uint8)


class WaveArchive:
    """Commit evidence before its support-answer journal entry, then seal the wave."""
    def __init__(self, root, k, wave):
        self.wave = wave
        path = archive_path(root, k)
        self.db = sqlite3.connect(path)
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.executescript("""
        CREATE TABLE IF NOT EXISTS batches(wave INTEGER, start INTEGER, dead INTEGER, maximal INTEGER,
                                           records BLOB NOT NULL, PRIMARY KEY(wave,start));
        CREATE TABLE IF NOT EXISTS waves(wave INTEGER PRIMARY KEY, dead INTEGER, maximal INTEGER);
        """)
        syncdir(path.parent)
        self.prior = {row[0] for row in self.db.execute("SELECT start FROM batches WHERE wave=?", (wave,))}

    def accept(self, answers, dtype, first, result, arrays):
        data, evidence = arrays
        flags = data.reshape(-1).view(dtype)
        dead = int(np.count_nonzero(flags['supported'] == 0))
        maximal = result['maximal_proofs']
        if evidence.size:
            if result['dead_proofs'] != dead or dead + maximal == 0:
                raise RuntimeError("Proof count mismatch")
            with self.db:
                self.db.execute("INSERT OR REPLACE INTO batches VALUES(?,?,?,?,?)",
                                (self.wave, first, dead, maximal, evidence.tobytes()))
        elif dead or maximal or result['dead_proofs']:
            raise RuntimeError("Missing batch proof")
        elif first in self.prior:
            # A shutdown between the evidence commit and the answer commit can leave a stale batch.
            with self.db:
                self.db.execute("DELETE FROM batches WHERE wave=? AND start=?", (self.wave,first))
        answers.commit(first, data, result)

    def seal(self, dead, maximal):
        counts = self.db.execute("SELECT coalesce(sum(dead),0),coalesce(sum(maximal),0) FROM batches WHERE wave=?",
                                 (self.wave,)).fetchone()
        if counts != (dead, maximal):
            raise RuntimeError("Certificate archive and support answers disagree")
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO waves VALUES(?,?,?)", (self.wave, dead, maximal))

    def close(self):
        self.db.close()
