import sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

F, verts, idx, adj, loops = build_pq(2)
N=len(verts)
adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
# add one twin of vertex 0
n=N+1
nbr=[set() for _ in range(n)]
for i in range(N):
    for k in range(N):
        if (adjS[i]>>k)&1:
            nbr[i].add(k)
# twin 27 adjacent to all neighbours of 0
for k in range(N):
    if (adjS[0]>>k)&1:
        nbr[27].add(k); nbr[k].add(27)
E=sum(len(s) for s in nbr)//2
print("one twin: n",n,"e",E,"coeff",E/n**1.5)
m=solve_subgraph(n,nbr)
print("F present:",m is not None)
if m: print(m)
