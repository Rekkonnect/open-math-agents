import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

def pq_spread_book(j, T_cols, t):
    # T_cols: list of (column index, points per column) selecting core vertices
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    cols={}
    for i,v in enumerate(verts): cols.setdefault(v[0],[]).append(i)
    col_list=list(cols.values())
    T=[]
    for (ci,cnt) in T_cols:
        T += col_list[ci][:cnt]
    n=N+t
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(t)]
    for k in range(t):
        w=N+k
        for u in T:
            nbr[w].add(u); nbr[u].add(w)
    return n,nbr,T

for T_cols in ([(0,2),(1,2)],[(0,1),(1,1),(2,1),(3,1)],[(0,4)]):
    n,nbr,T=pq_spread_book(3,T_cols,2); E=sum(len(s) for s in nbr)//2
    print("Q=27 T_cols",T_cols,"T",T,"n",n,"e",E,"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
