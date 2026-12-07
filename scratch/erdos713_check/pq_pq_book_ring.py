import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph

def pq_pq_book_ring(j, m, share_vertices=(0,0,0,0,0,0)):
    # Two P_Q blocks and one K_{9,m} block in a ring, each consecutive pair
    # sharing one vertex. share_vertices = (p1a,p1b,p2a,p2b,k1,k2)
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    # ids: P1 0..N-1, P2 N..2N-1, K 2N..2N+9+m-1
    origN=2*N+9+m
    nbr=[set() for _ in range(origN)]
    for base in (0,N):
        for i in range(N):
            for k in range(N):
                if (adjS[i]>>k)&1:
                    nbr[base+i].add(base+k)
    K0=2*N; A2=list(range(K0,K0+9)); B2=list(range(K0+9,origN))
    for a in A2:
        for b in B2:
            nbr[a].add(b); nbr[b].add(a)
    # glue: P1 vertex p1a to P2 vertex p2a; P2 p2b to K k1; K k2 to P1 p1b
    p1a,p1b,p2a,p2b,k1,k2=share_vertices
    # We will merge pairs via union-find
    parent=list(range(origN))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(x,y):
        rx,ry=find(x),find(y)
        if rx!=ry: parent[ry]=rx
    union(p1a, N+p2a)
    union(N+p2b, K0+k1)
    union(K0+k2, p1b)
    roots={}
    for v in range(origN):
        r=find(v); roots.setdefault(r,[]).append(v)
    mp={}
    for r,vs in roots.items():
        for v in vs: mp[v]=r
    rootlist=sorted(set(mp.values())); rel={r:i for i,r in enumerate(rootlist)}
    n=len(rootlist); out=[set() for _ in range(n)]
    for v in range(origN):
        for x in nbr[v]:
            a,b=rel[mp[v]],rel[mp[x]]
            if a!=b: out[a].add(b)
    return n,out

for j in (2,):
    for sv in [(0,1,0,1,0,1),(0,2,0,1,0,1),(0,1,0,2,0,1)]:
        n,nbr=pq_pq_book_ring(j,12,sv); E=sum(len(s) for s in nbr)//2
        G=nx.Graph(); G.add_nodes_from(range(n))
        for i,s in enumerate(nbr):
            for j2 in s:
                if i<j2: G.add_edge(i,j2)
        print("ring PQ-PQ-K9,12 sv",sv,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
        st=time.time(); mp=solve_subgraph(n,nbr)
        print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
        if mp: print("  mapping",mp, flush=True)
