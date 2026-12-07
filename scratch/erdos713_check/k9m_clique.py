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
print("base K9,14 n",n,"e",sum(len(s) for s in nbr)//2)
# all 9-side internal edges (K9 join independent 14)
edges9=[(i,j) for i in range(9) for j in range(i+1,9)]
nb=add_edges(nbr,edges9)
print("K9 join I14 n",n,"e",sum(len(s) for s in nb)//2,"coeff",sum(len(s) for s in nb)/2/n**1.5)
st=time.time(); mp=solve_subgraph(n,nb); print("  F",mp is not None,"time",round(time.time()-st,2))
if mp: print("  mapping",mp)
# matching of 4 edges in the 9-side
edges4=[(0,1),(2,3),(4,5),(6,7)]
nb=add_edges(nbr,edges4)
print("K9,14 + 4 matching 9-edges e",sum(len(s) for s in nb)//2)
st=time.time(); mp=solve_subgraph(n,nb); print("  F",mp is not None,"time",round(time.time()-st,2))
if mp: print("  mapping",mp)
