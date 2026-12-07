import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq
from satF import solve_subgraph

def pq_k9m_2sum(j, m, u1=0, v1=1, u2=0, v2=1):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    origN = N + 9 + m
    nbr=[set() for _ in range(origN)]
    for i in range(N):
        for k in range(N):
            if (adjS[i]>>k)&1: nbr[i].add(k)
    A2=list(range(N,N+9)); B2=list(range(N+9,origN))
    for a in A2:
        for b in B2:
            nbr[a].add(b); nbr[b].add(a)
    mapping={i:i for i in range(N)}
    mapping[N+u2]=u1; mapping[N+v2]=v1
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

for m in (12,):
    for pair in [(0,1),(0,2),(0,4)]:
        n,nbr=pq_k9m_2sum(2,m,u1=pair[0],v1=pair[1],u2=0,v2=1)
        E=sum(len(s) for s in nbr)//2
        G=nx.Graph(); G.add_nodes_from(range(n))
        for i,s in enumerate(nbr):
            for j in s:
                if i<j: G.add_edge(i,j)
        print("2sum pair",pair,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
        if nx.is_biconnected(G):
            st=time.time(); mp=solve_subgraph(n,nbr)
            print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
            if mp: print("  mapping",mp, flush=True)
