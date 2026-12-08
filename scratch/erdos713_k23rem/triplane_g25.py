"""Search for a (25,9,3) difference set in Z_5^2 and test the developed triplane."""

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "erdos713_k2join"))
from jlib import *
from triplane_search import develop_cyclic, test_graph


def add(a, b):
    return ((a[0] + b[0]) % 5, (a[1] + b[1]) % 5)


def sub(a, b):
    return ((a[0] - b[0]) % 5, (a[1] - b[1]) % 5)


def search_g25(k=9, lam=3, node_limit=20_000_000, time_limit=600):
    elems = [(a, b) for a in range(5) for b in range(5)]
    idx = {e: i for i, e in enumerate(elems)}
    counts = [0] * 25
    D = [elems[0]]
    nodes = [0]
    t0 = time.time()

    def add_el(x):
        for d in D:
            df = sub(x, d)
            i = idx[df]
            if i:
                counts[i] += 1
                if counts[i] > lam:
                    return False
                j = idx[sub((0, 0), df)]
                counts[j] += 1
                if counts[j] > lam:
                    return False
        return True

    def remove_el(x):
        for d in D:
            df = sub(x, d)
            i = idx[df]
            if i:
                counts[i] -= 1
                counts[idx[sub((0, 0), df)]] -= 1

    def rec(start):
        nodes[0] += 1
        if nodes[0] > node_limit or time.time() - t0 > time_limit:
            raise TimeoutError
        if len(D) == k:
            return all(counts[i] == lam for i in range(1, 25))
        for pos in range(start, 25):
            x = elems[pos]
            # add
            ok = True
            added = []
            for d in D:
                df = sub(x, d)
                i = idx[df]
                if i:
                    counts[i] += 1
                    added.append(i)
                    if counts[i] > lam:
                        ok = False
                        break
                    j = idx[sub((0, 0), df)]
                    counts[j] += 1
                    added.append(j)
                    if counts[j] > lam:
                        ok = False
                        break
            if not ok:
                for i in added:
                    counts[i] -= 1
                continue
            D.append(x)
            try:
                if rec(pos + 1):
                    return True
            finally:
                D.pop()
                for d in D:
                    df = sub(x, d)
                    i = idx[df]
                    if i:
                        counts[i] -= 1
                        counts[idx[sub((0, 0), df)]] -= 1
        return False

    try:
        ok = rec(1)
    except TimeoutError:
        print(f"search timed out after {time.time()-t0:.1f}s ({nodes[0]} nodes)")
        return None
    print(f"search: {'FOUND' if ok else 'none'} in {time.time()-t0:.1f}s ({nodes[0]} nodes)")
    return D if ok else None


def develop_g25(D):
    elems = [(a, b) for a in range(5) for b in range(5)]
    v = 25
    n = 2 * v
    adj = [0] * n
    for g in elems:
        gi = g[0] * 5 + g[1]
        for d in D:
            p = add(g, d)
            pi = p[0] * 5 + p[1]
            add_edge(adj, pi, v + gi)
    return adj, n


if __name__ == "__main__":
    D = search_g25()
    if D:
        print("D =", D)
        adj, n = develop_g25(D)
        # verify max codegree
        print("maxcodeg", max(codeg_hist(adj, n)), "n", n, "e", edge_count(adj, n))
        test_graph(adj, n, "triplane(25,9,3) Z5^2")
