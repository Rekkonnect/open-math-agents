import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9m(m):
    n=9+m; nbr=[set() for _ in range(n)]
    for a in range(9):
        for b in range(9,9+m):
            nbr[a].add(b); nbr[b].add(a)
    return n,nbr

def add(nbr,edges):
    nb=[set(s) for s in nbr]
    for u,v in edges: nb[u].add(v); nb[v].add(u)
    return nb
n,nbr=k9m(14)
for edges in ([(9,10),(11,12)], [(9,10),(11,12),(13,14)], [(9,10),(11,12),(13,14),(15,16)]):
    nb=add(nbr,edges); E=sum(len(s) for s in nb)//2
    print("B-edges",edges,"e",E, flush=True)
    st=time.time(); mp=solve_subgraph(n,nb)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
