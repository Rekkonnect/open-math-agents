import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
# K_{11,11} plus one new vertex on side B adjacent to 9 of the 11 vertices of side A
for deg in (9,10):
    A=list(range(11)); B=list(range(11,22)); w=22
    n=23; nbr=[set() for _ in range(n)]
    for a in A:
        for b in B:
            nbr[a].add(b); nbr[b].add(a)
    for a in A[:deg]:
        nbr[w].add(a); nbr[a].add(w)
    E=sum(len(s) for s in nbr)//2
    print("deg",deg,"n",n,"e",E,"coeff",E/n**1.5)
    st=time.time(); m=solve_subgraph(n,nbr)
    print("  F",m is not None,"time",round(time.time()-st,2))
    if m: print("  mapping",m)
