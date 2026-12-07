import sys, time, random
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

def pq_spread_book_T(j, T, t):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    n=N+t
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(t)]
    for k in range(t):
        w=N+k
        for u in T:
            nbr[w].add(u); nbr[u].add(w)
    return n,nbr

for j in (4,):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); rng=random.Random(11)
    for trial in range(5):
        T=rng.sample(range(N),4)
        n,nbr=pq_spread_book_T(j,T,2)
        st=time.time(); mp=solve_subgraph(n,nbr)
        print("Q",3**j,"trial",trial,"T",T,"F",mp is not None,"time",round(time.time()-st,2), flush=True)
        if mp is None:
            print("  F-FREE CANDIDATE",T, flush=True); break
