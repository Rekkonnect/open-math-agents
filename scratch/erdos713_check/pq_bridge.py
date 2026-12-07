import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

def pq_plus_k9m(j, m, bridge=(0,0)):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    n=N+9+m
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)]
    nbr += [set() for _ in range(n-N)]
    # K_{9,m}: A2=N..N+8, B2=N+9..n-1
    for a in range(N,N+9):
        for b in range(N+9,n):
            nbr[a].add(b); nbr[b].add(a)
    u,v=bridge
    u=u; v=N+v
    nbr[u].add(v); nbr[v].add(u)
    return n,nbr

for m in (12,14):
    n,nbr=pq_plus_k9m(2,m)
    E=sum(len(s) for s in nbr)//2
    print("P9 + K_{9,%d} + bridge: n=%d e=%d coeff=%.4f"%(m,n,E,E/n**1.5), flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
