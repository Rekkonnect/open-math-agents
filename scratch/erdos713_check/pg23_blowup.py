import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def pg23():
    vecs=[v for v in itertools.product(range(3),repeat=3) if any(v)]
    pts=set(); lines=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=1 if x==1 else 2
                w=tuple((y*inv)%3 for y in v); pts.add(w); lines.add(w); break
    pts=sorted(pts); lines=sorted(lines); G=nx.Graph()
    for i,p in enumerate(pts): G.add_node(('p',i))
    for j,l in enumerate(lines): G.add_node(('l',j))
    for i,p in enumerate(pts):
        for j,l in enumerate(lines):
            if sum(p[k]*l[k] for k in range(3))%3==0:
                G.add_edge(('p',i),('l',j))
    return G
def blowup(G,t):
    nodes=list(G.nodes()); idx={v:i for i,v in enumerate(nodes)}
    n=len(nodes)*t; nbr=[set() for _ in range(n)]
    def vid(v,s): return idx[v]*t+s
    for u,v in G.edges():
        for s in range(t):
            for r in range(t):
                a,b=vid(u,s),vid(v,r); nbr[a].add(b); nbr[b].add(a)
    return n,nbr
G=pg23()
for t in (2,3,4,5):
    n,nbr=blowup(G,t); E=sum(len(s) for s in nbr)//2
    print("PG(2,3)[K_%d] n=%d e=%d coeff=%.4f"%(t,n,E,E/n**1.5), flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
