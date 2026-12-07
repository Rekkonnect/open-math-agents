import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph

def pq_pq_2sum(j, u1,v1,u2,v2):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    origN=2*N; nbr=[set() for _ in range(origN)]
    for base in (0,N):
        for i in range(N):
            for k in range(N):
                if (adjS[i]>>k)&1: nbr[base+i].add(base+k)
    parent=list(range(origN))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(x,y):
        rx,ry=find(x),find(y)
        if rx!=ry: parent[ry]=rx
    union(u1,N+u2); union(v1,N+v2)
    roots={}
    for v in range(origN): roots.setdefault(find(v),[]).append(v)
    mp={}
    for r,vs in roots.items():
        for v in vs: mp[v]=r
    rl=sorted(set(mp.values())); rel={r:i for i,r in enumerate(rl)}
    n=len(rl); out=[set() for _ in range(n)]
    for v in range(origN):
        for x in nbr[v]:
            a,b=rel[mp[v]],rel[mp[x]]
            if a!=b: out[a].add(b)
    return n,out
for pair in [(0,1),(0,2)]:
    n,nbr=pq_pq_2sum(2,pair[0],pair[1],0,1); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("P9 2sum pair",pair,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
