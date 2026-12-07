import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k11_plus(neigh):
    A=list(range(11)); B=list(range(11,22)); w=22; n=23
    nbr=[set() for _ in range(n)]
    for a in A:
        for b in B:
            nbr[a].add(b); nbr[b].add(a)
    for u in neigh:
        nbr[w].add(u); nbr[u].add(w)
    return n,nbr
for neigh in ([0,1,11],[0,1,2],[0,11,12],[0,1],[0,11]):
    n,nbr=k11_plus(neigh); E=sum(len(s) for s in nbr)//2
    print("neigh",neigh,"deg",len(neigh),"e",E, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
