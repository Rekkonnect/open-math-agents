import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9m_plus_outside(m, deg):
    # A=0..8, B=9..9+m-1, new vertex w=9+m adjacent to first deg vertices of B
    n=9+m+1; nbr=[set() for _ in range(n)]
    for a in range(9):
        for b in range(9,9+m):
            nbr[a].add(b); nbr[b].add(a)
    w=9+m
    for b in range(9,9+deg):
        nbr[w].add(b); nbr[b].add(w)
    return n,nbr

for m in (14,20):
    for deg in (1,2,3):
        n,nbr=k9m_plus_outside(m,deg)
        E=sum(len(s) for s in nbr)//2
        print("m",m,"deg",deg,"n",n,"e",E,"coeff",E/n**1.5)
        st=time.time(); mp=solve_subgraph(n,nbr)
        print("  F",mp is not None,"time",round(time.time()-st,2))
        if mp: print("  mapping",mp)
