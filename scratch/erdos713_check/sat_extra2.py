import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

F, verts, idx, adj, loops = build_pq(2)
n=len(verts)
adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
missing=[(i,j) for i in range(n) for j in range(i+1,n) if not ((adjS[i]>>j)&1)]
# pick cross-column missing edges
cross=[(i,j) for i,j in missing if verts[i][0]!=verts[j][0]]
print("cross missing",len(cross))
for k,(u,v) in enumerate(cross[:5]):
    nbr=[set(j for j in range(n) if (adjS[i]>>j)&1) for i in range(n)]
    nbr[u].add(v); nbr[v].add(u)
    t=time.time()
    m=solve_subgraph(n,nbr)
    print("edge",u,v,verts[u],verts[v],"F",m is not None,"time",round(time.time()-t,2))
    if m: print("  mapping",m); break
