import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9_join_ind(m):
    n=9+m; nbr=[set() for _ in range(n)]
    # clique 0..8
    for i in range(9):
        for j in range(i+1,9):
            nbr[i].add(j); nbr[j].add(i)
    # complete bipartite clique-independent
    for i in range(9):
        for j in range(9,n):
            nbr[i].add(j); nbr[j].add(i)
    return n,nbr
for m in (12,13,14):
    n,nbr=k9_join_ind(m); E=sum(len(s) for s in nbr)//2
    print("K9 join I_%d n=%d e=%d coeff=%.4f"%(m,n,E,E/n**1.5), flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
