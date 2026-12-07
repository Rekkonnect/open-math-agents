import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
from book_ring import book_ring
import networkx as nx

def add_cross_vertices(n0,nbr0, t):
    # choose one B vertex per book? ring has 3 books; B vertices are the high-index blocks
    # identify B vertices as those with degree 9 in the ring? Use the last m per book unknown.
    # Instead, choose 3 vertices with degree 9 and pairwise far; add t new vertices each adjacent to them.
    deg=[len(s) for s in nbr0]
    cand=[i for i,d in enumerate(deg) if d==9]
    # pick 3 spread candidates
    chosen=[cand[0],cand[len(cand)//3],cand[2*len(cand)//3]]
    n=n0+t; nbr=[set(s) for s in nbr0]+[set() for _ in range(t)]
    for k in range(t):
        w=n0+k
        for u in chosen:
            nbr[w].add(u); nbr[u].add(w)
    return n,nbr,chosen
n0,nbr0=book_ring(3,12)
print("ring n,m",n0,sum(len(s) for s in nbr0)//2, flush=True)
for t in (1,2,3):
    n,nbr,ch=add_cross_vertices(n0,nbr0,t); E=sum(len(s) for s in nbr)//2
    print("t",t,"chosen",ch,"n",n,"e",E, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
