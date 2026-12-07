import sys, random
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq, popcount
from itertools import combinations

for j in (2,3):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); Q=F.q
    # full adjacency including loops
    A=adj
    # check A^2 entries
    ok=True; diag=set(); same=set(); cross=set()
    for u in range(N):
        for v in range(N):
            s=0
            au=A[u]; av=A[v]
            # common neighbours incl loops: sum over w A[u,w]A[v,w]
            s=popcount(au & av)
            if u==v: diag.add(s)
            elif verts[u][0]==verts[v][0]: same.add(s)
            else: cross.add(s)
    print("Q",Q,"A^2 diag",diag,"same",same,"cross",cross)
    # random subsets S of core, check r^2+2 sum r_x^2 <= Q r + small
    rng=random.Random(j)
    worst=0
    for trial in range(200):
        r=rng.randrange(1,min(N,Q)+1)
        S=rng.sample(range(N),r)
        col={}
        for u in S: col[verts[u][0]]=col.get(verts[u][0],0)+1
        val=r*r+2*sum(x*x for x in col.values())
        rhs=Q*r
        worst=max(worst,val-rhs)
    print("  max (r^2+2sum rx^2 - Qr) over random S:", worst)
