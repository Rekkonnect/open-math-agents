import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9m(m):
    n=9+m; nbr=[set() for _ in range(n)]
    for a in range(9):
        for b in range(9,9+m):
            nbr[a].add(b); nbr[b].add(a)
    return n,nbr

def add_edges(nbr, edges):
    nb=[set(s) for s in nbr]
    for u,v in edges:
        nb[u].add(v); nb[v].add(u)
    return nb

n,nbr=k9m(14)
for edges in ([(0,1)], [(0,1),(2,3)], [(0,1),(2,3),(4,5),(6,7)]):
    nb=add_edges(nbr,edges)
    print("edges",edges,"e",sum(len(s) for s in nb)//2, flush=True)
    st=time.time(); mp=solve_subgraph(n,nb)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
