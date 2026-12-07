import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph

def book_ring(k, m):
    # k books K_{9,m}; identify the last A vertex of book i with the first A of i+1
    ids=0; nbr=[]
    A_all=[]; B_all=[]
    for i in range(k):
        A=list(range(ids,ids+9)); ids+=9
        B=list(range(ids,ids+m)); ids+=m
        nbr += [set() for _ in range(9+m)]
        A_all.append(A); B_all.append(B)
    # build edges first
    for i in range(k):
        for a in A_all[i]:
            for b in B_all[i]:
                nbr[a].add(b); nbr[b].add(a)
    # merge A_all[i][-1] into A_all[(i+1)%k][0]
    parent=list(range(ids))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(x,y):
        rx,ry=find(x),find(y)
        if rx!=ry: parent[ry]=rx
    for i in range(k):
        union(A_all[i][-1], A_all[(i+1)%k][0])
    roots={}
    for v in range(ids):
        r=find(v); roots.setdefault(r,[]).append(v)
    mp={}
    for r,vs in roots.items():
        for v in vs: mp[v]=r
    # use roots as ids, relabel
    rootlist=sorted(set(mp.values())); rel={r:i for i,r in enumerate(rootlist)}
    n=len(rootlist); out=[set() for _ in range(n)]
    for v in range(ids):
        for x in nbr[v]:
            a,b=rel[mp[v]],rel[mp[x]]
            if a!=b: out[a].add(b)
    return n,out

for k in (3,4):
    n,nbr=book_ring(k,12); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("ring k",k,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
