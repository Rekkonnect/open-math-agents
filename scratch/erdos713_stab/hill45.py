"""Local search around the densest F-free induced subgraph of a (45,12,3,3) graph.

greedy45.py found graph 4, S = [8,12..44], n=34, e=160, coeff=0.8071, F-free.
Can a swap/add/repair step push the coefficient above sqrt(3)/2 = 0.8660?
At n=34 that needs e >= 172; at n=35, e >= 180; at n=36, e >= 187.

Run: python scratch/erdos713_stab/hill45.py
"""
import random
import sys
import time

sys.path.insert(0, "scratch/erdos713_stab")
from fourlemma_hosts import find_F
from greedy45 import induced, stats
from srg45 import parse_graphs, RAW

BEST = [8] + list(range(12, 45))  # graph 4, n=34


def main():
    graphs = parse_graphs(RAW)
    adj = graphs[4]
    rng = random.Random(4477)
    out = []

    def evalset(S, tag):
        order, h = induced(adj, S)
        s = stats(h)
        sat, mapping, el = find_F(h)
        line = f"{tag}: n={s['n']} e={s['e']} coeff={s['coeff']:.4f} W={s['W']} F={'YES' if sat else 'NO'} ({el:.2f}s)"
        print(line, flush=True)
        out.append(line)
        return sat, s, order, h, mapping

    S = set(BEST)
    sat, s, order, h, mapping = evalset(S, "start")
    assert sat is False

    # 1. single additions
    for v in [x for x in range(45) if x not in S]:
        S2 = S | {v}
        sat2, s2, *_ = evalset(S2, f"add {v}")
        if sat2 is False and s2["coeff"] > s["coeff"]:
            out.append(f"  NEW BEST by add {v}: {s2}")

    # 2. add-then-repair: add v, find an F copy, delete a vertex of the copy
    deleted = [x for x in range(45) if x not in S]
    deleted.sort(key=lambda v: -sum(1 for u in S if adj[v][u]))
    for v in deleted[:6]:
        S2 = S | {v}
        order2, h2 = induced(adj, S2)
        sat2, mapping2, el2 = find_F(h2)
        if sat2 is False:
            continue
        used = sorted({order2[i] for i in mapping2.values()})
        used.sort(key=lambda u: len(h2[order2.index(u)]))
        for u in used[:6]:
            if u == v:
                continue
            S3 = S2 - {u}
            sat3, s3, *_ = evalset(S3, f"swap +{v} -{u}")
            if sat3 is False and s3["coeff"] > 0.80:
                out.append(f"  CANDIDATE +{v} -{u}: {s3}")

    open("scratch/erdos713_stab/hill45.out", "w", encoding="utf-8").write("\n".join(out) + "\n")
    print("wrote scratch/erdos713_stab/hill45.out")


if __name__ == "__main__":
    main()
