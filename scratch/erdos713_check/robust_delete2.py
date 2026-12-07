import sys, random
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph
F, verts, idx, adj, loops = build_pq(2)
n=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
edges=[(i,k) for i in range(n) for k in range(i+1,n) if (adjS[i]>>k)&1]
rng=random.Random(1); add=(0,4)
for k in range(6):
    deleted=rng.sample(edges,2)
    nbr=[set(j for j in range(n) if (adjS[i]>>j)&1) for i in range(n)]
    for u,v in deleted:
        nbr[u].discard(v); nbr[v].discard(u)
    u,v=add; nbr[u].add(v); nbr[v].add(u)
    m=solve_subgraph(n,nbr)
    print("delete",deleted,"add",add,"F",m is not None)
