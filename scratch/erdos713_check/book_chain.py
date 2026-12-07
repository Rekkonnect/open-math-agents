import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph

def book_chain(k, m, share=2):
    # k books K_{9,m}; A_i size 9, B_i size m. Glue the first 'share' A vertices
    # of book i+1 to the last 'share' A vertices of book i (new ids for others).
    nbr=[]; next_id=0
    prev_shared=[]
    for i in range(k):
        A=[next_id+j for j in range(9)]; next_id+=9
        B=[next_id+j for j in range(m)]; next_id+=m
        nbr += [set() for _ in range(9+m)]
        for a in A:
            for b in B:
                nbr[a].add(b); nbr[b].add(a)
        if i>0:
            # glue A[0:share] to prev_shared
            for j in range(share):
                u=A[j]; v=prev_shared[j]
                # merge u into v: move u's neighbors to v, remove u
                for x in list(nbr[u]):
                    if x!=v:
                        nbr[v].add(x); nbr[x].discard(u); nbr[x].add(v)
                nbr[v].discard(u)
                nbr[u]=set()
        prev_shared=A[9-share:9]
    # remove empty vertices (glued) and relabel
    alive=[i for i,s in enumerate(nbr) if s]
    mp={v:i for i,v in enumerate(alive)}
    n=len(alive); out=[set() for _ in range(n)]
    for v in alive:
        for x in nbr[v]:
            if x in mp:
                a,b=mp[v],mp[x]
                if a!=b: out[a].add(b)
    return n,out

for k in (2,3):
    n,nbr=book_chain(k,12)
    E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("chain k",k,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
