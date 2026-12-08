"""Build small triplanes (symmetric 2-(v,k,3) designs) and deletion-test them.

(11,6,3): complement of the cyclic biplane 2-(11,5,2).
(25,9,3), (31,10,3), (45,12,3): search for a cyclic difference set by
backtracking (fix 0 in D, prune when a difference multiplicity exceeds 3).
The development gives the symmetric design and its incidence graph.
"""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from triplane_search import develop_cyclic, test_graph


def backtrack_diffset(v, k, lam=3, node_limit=5_000_000, time_limit=600):
    """Find a (v,k,lam) cyclic difference set containing 0, or None."""
    counts = [0] * v
    D = [0]
    nodes = [0]
    t0 = time.time()

    def add(x, sign):
        for d in D:
            diff = (x - d) % v
            if diff:
                counts[diff] += sign
                if sign == 1 and counts[diff] > lam:
                    return False
                rev = (-diff) % v
                counts[rev] += sign
                if sign == 1 and counts[rev] > lam:
                    return False
        return True

    def remove(x):
        for d in D:
            diff = (x - d) % v
            if diff:
                counts[diff] -= 1
                counts[(-diff) % v] -= 1

    def rec(start):
        nodes[0] += 1
        if nodes[0] > node_limit or time.time() - t0 > time_limit:
            raise TimeoutError
        if len(D) == k:
            return all(counts[i] == lam for i in range(1, v))
        # need k-len(D) more from [start, v)
        for x in range(start, v):
            # add x
            ok = True
            for d in D:
                diff = (x - d) % v
                if diff:
                    counts[diff] += 1
                    if counts[diff] > lam:
                        ok = False
                        # rollback
                        for dd in D:
                            df = (x - dd) % v
                            if df:
                                counts[df] -= 1
                                counts[(-df) % v] -= 1
                        break
                    counts[(-diff) % v] += 1
                    if counts[(-diff) % v] > lam:
                        ok = False
                        for dd in D:
                            df = (x - dd) % v
                            if df:
                                counts[df] -= 1
                                counts[(-df) % v] -= 1
                        break
            if not ok:
                continue
            D.append(x)
            try:
                if rec(x + 1):
                    return True
            finally:
                D.pop()
                for d in D:
                    diff = (x - d) % v
                    if diff:
                        counts[diff] -= 1
                        counts[(-diff) % v] -= 1
        return False

    try:
        ok = rec(1)
    except TimeoutError:
        print(f"  search for ({v},{k},{lam}) timed out after {time.time()-t0:.1f}s "
              f"({nodes[0]} nodes)")
        return None
    print(f"  search ({v},{k},{lam}): {'FOUND' if ok else 'none'} "
          f"in {time.time()-t0:.1f}s ({nodes[0]} nodes)")
    return list(D) if ok else None


def complement_biplane_11():
    D = [1, 3, 4, 5, 9]
    comp = [x for x in range(11) if x not in D]
    return comp


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "11"):
        D = complement_biplane_11()
        print("(11,6,3) complement biplane difference set:", D)
        # verify
        from triplane_search import is_difference_set
        print("  difference set:", is_difference_set(D, 11))
        test_graph(*develop_cyclic(D, 11), name="triplane(11,6,3)")
    if which in ("all", "25"):
        print("(25,9,3) cyclic difference set search:")
        D = backtrack_diffset(25, 9, time_limit=300)
        if D:
            print("  D =", D)
            test_graph(*develop_cyclic(D, 25), name="triplane(25,9,3)")
    if which in ("all", "31"):
        print("(31,10,3) cyclic difference set search:")
        D = backtrack_diffset(31, 10, time_limit=600)
        if D:
            print("  D =", D)
            test_graph(*develop_cyclic(D, 31), name="triplane(31,10,3)")


if __name__ == "__main__":
    main()
