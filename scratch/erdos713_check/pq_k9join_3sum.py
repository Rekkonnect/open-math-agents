import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph

def k9_join_ind(m):
    n=9+m; nbr=[set() for _ in range(n)]
    for i in range(9):
        for j in range(i+1,9):
            nbr[i].add(j); nbr[j].add(i)
    for i in range(9):
        for j in range(9,n):
            nbr[i].add(j); nbr[j].add(i)
    return n,nbr

def glue_pq_k9(pq_j, m, pq_vertices=(0,1,2)):
    F, verts, idx, adj, loops = build_pq(pq_j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    n2,nbr2=k9_join_ind(m)
    # ids: P_Q 0..N-1, K 9-join ids N..N+n2-1; glue first 3 clique vertices to pq_vertices
    n=N+n2-3
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(n-N)]
    # map K vertices: clique 0,1,2 -> pq_vertices; clique 3..8 -> new; B -> new
    mapk={}
    for i in range(3): mapk[i]=pq_vertices[i]
    nxt=N
    for i in range(3,n2):
        mapk[i]=nxt; nxt+=1
    for u in range(n2):
        for v in nbr2[u]:
            if u<v:
                a,b=mapk[u],mapk[v]
                if a!=b: nbr[a].add(b); nbr[b].add(a)
    return n,nbr

for m in (12,20):
    n,nbr=glue_pq_k9(2,m); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("P9 3sum K9joinI_%d n=%d e=%d biconnected=%s coeff=%.4f"%(m,n,E,nx.is_biconnected(G),E/n**1.5), flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
