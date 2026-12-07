import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph

def pq_k24_2sum(j, u1=0, v1=1, glue_y=(0,1)):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    # G2: x0,x1 (size2), y0..y3 (size4), complete bipartite; ids N..N+5
    origN=N+6
    nbr=[set() for _ in range(origN)]
    for i in range(N):
        for k in range(N):
            if (adjS[i]>>k)&1: nbr[i].add(k)
    x0,x1=N,N+1; ys=[N+2,N+3,N+4,N+5]
    for x in (x0,x1):
        for y in ys:
            nbr[x].add(y); nbr[y].add(x)
    # glue u1,v1 to ys[glue_y[0]], ys[glue_y[1]]
    mapping={i:i for i in range(N)}
    mapping[ys[glue_y[0]]]=u1; mapping[ys[glue_y[1]]]=v1
    nxt=N
    for x in range(N,origN):
        if x not in mapping:
            mapping[x]=nxt; nxt+=1
    n=nxt
    out=[set() for _ in range(n)]
    for x in range(origN):
        for y in nbr[x]:
            a,b=mapping[x],mapping[y]
            if a!=b: out[a].add(b)
    return n,out

for j in (2,):
    for pair in [(0,1),(0,2)]:
        n,nbr=pq_k24_2sum(j,u1=pair[0],v1=pair[1])
        E=sum(len(s) for s in nbr)//2
        G=nx.Graph(); G.add_nodes_from(range(n))
        for i,s in enumerate(nbr):
            for j2 in s:
                if i<j2: G.add_edge(i,j2)
        print("Q",3**j,"2sum K24 pair",pair,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
        if nx.is_biconnected(G):
            st=time.time(); mp=solve_subgraph(n,nbr)
            print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
            if mp: print("  mapping",mp, flush=True)
