"""Reject a corrupted facet transport, an incomplete stabilizer, and a false extension mask."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import numpy as np


def reject(cmd, expected):
    result = subprocess.run(cmd, capture_output=True, text=True)
    if result.returncode == 0 or expected not in result.stderr:
        raise ValueError(f"Expected failure {expected!r}, saw {result.returncode}: {result.stderr}")
    print(expected, "-> rejected")


def linked_directory(source, target):
    target.mkdir()
    for p in source.iterdir():
        if p.is_file():
            (target/p.name).symlink_to(p.resolve())


def replace_file(target, data):
    target.unlink()
    target.write_bytes(data)


def controls(run, waves, cache, verify):
    with TemporaryDirectory() as temporary:
        tmp = Path(temporary)
        hints = tmp/'hints'
        linked_directory(cache, hints)
        # Do not allow a corrupt atlas to be written to the original cache.
        (hints/'002.atlas').unlink()
        perm = hints/'002.perm'
        original = perm.read_bytes()
        replace_file(perm, b'\xff\xff' + original[2:])
        command = [verify,'atlas',run,waves,hints,'2']
        reject(command,'Bad first chart')
        replace_file(perm,original)
        aut = hints/'002.aut'
        data = bytearray(aut.read_bytes())
        data[2:4] = data[0:2]
        replace_file(aut,data)
        reject(command,'Invalid or duplicate stabilizer element')
        wrong = tmp/'waves'
        linked_directory(waves, wrong)
        archive = wrong/'extra-006.npy'
        masks = np.load(archive,allow_pickle=False)
        dead = np.flatnonzero(np.load(wrong/'wave-006.npy',allow_pickle=False))
        i = int(dead[0])
        parent = np.load(run/'size-006'/'frontier.npy',allow_pickle=False)[i]
        d = int(parent[0])
        masks[i,d//64] |= np.uint64(1 << (d % 64))
        archive.unlink()
        np.save(archive,masks,allow_pickle=False)
        reject([verify,'prune',run,wrong,cache,'6',str(i),str(i+1)],
               'Recorded extra is a member or a critical child')


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    for name in ('run','waves','cache','verify'):
        args.add_argument(name,type=Path)
    a = args.parse_args()
    controls(a.run.resolve(),a.waves.resolve(),a.cache.resolve(),a.verify.resolve())
