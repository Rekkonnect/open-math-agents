import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def ring_books(k,m):
    ids=0; nbr=[]; A_all=[]; B_all=[]
    for i in range(k):
        A=list(range(ids,ids+9)); ids+=9
        B=list(range(ids,ids+m)); ids+=m
        nbr += [set() for _ in range(9+m)]
        A_all.append(A); B_all.append(B)
    for i in range(k):
        for a in A_all[i]:
            for b in B_all[i]:
                nbr[a].add(b); nbr[b].add(a)
    parent=list(range(ids))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(x,y):
        rx,ry=find(x),find(y)
        if rx!=ry: parent[ry]=rx
    for i in range(k): union(A_all[i][-1], A_all[(i+1)%k][0])
    roots={}
    for v in range(ids): roots.setdefault(find(v),[]).append(v)
    mp={}
    for r,vs in roots.items():
        for v in vs: mp[v]=r
    rl=sorted(set(mp.values())); rel={r:i for i,r in enumerate(rl)}
    n=len(rl); out=[set() for _ in range(n)]
    for v in range(ids):
        for x in nbr[v]:
            a,b=rel[mp[v]],rel[mp[x]]
            if a!=b: out[a].add(b)
    # map B vertices to new ids (if B vertex was merged with an A? B not merged; use mp/rel)
    Bmap=[[rel[mp[b]] for b in B_all[i]] for i in range(k)]
    return n,out,Bmap

def add_cross(n0,nbr0,Bmap,t):
    n=n0+t; nbr=[set(s) for s in nbr0]+[set() for _ in range(t)]
    chosen=[]
    for i in range(t):
        # one B vertex per book, cycle through B entries
        for j in range(len(Bmap)):
            chosen.append(Bmap[j][i % len(Bmap[j])])
        w=n0+i
        for u in chosen[-len(Bmap):]:
            nbr[w].add(u); nbr[u].add(w)
    return n,nbr

for k,t in [(3,3),(4,4),(5,5)]:
    n0,nbr0,Bmap=ring_books(k,12)
    n,nbr=add_cross(n0,nbr0,Bmap,t); E=sum(len(s) for s in nbr)//2
    print("ring k",k,"t",t,"n",n,"e",E,"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
