import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def pg2q(q):
    vecs=[v for v in itertools.product(range(q),repeat=3) if any(v)]
    pts=set(); lines=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=pow(x,-1,q)
                w=tuple((y*inv)%q for y in v); pts.add(w); lines.add(w); break
    pts=sorted(pts); lines=sorted(lines); G=nx.Graph()
    for i,p in enumerate(pts): G.add_node(('p',i))
    for j,l in enumerate(lines): G.add_node(('l',j))
    for i,p in enumerate(pts):
        for j,l in enumerate(lines):
            if sum(p[k]*l[k] for k in range(3))%q==0:
                G.add_edge(('p',i),('l',j))
    return G
def k9join(m):
    n=9+m; nbr=[set() for _ in range(n)]
    for i in range(9):
        for j in range(i+1,9): nbr[i].add(j); nbr[j].add(i)
    for i in range(9):
        for j in range(9,n): nbr[i].add(j); nbr[j].add(i)
    return n,nbr
def glue_join_pg(m,q):
    n1,nbr1=k9join(m); G=pg2q(q)
    nodes=list(G.nodes()); base={v:i for i,v in enumerate(nodes)}
    n=n1+len(nodes)-3; nbr=[set(s) for s in nbr1]+[set() for _ in range(n-n1)]
    pts=[v for v in nodes if v[0]=='p']
    ident=pts[:3]
    # map PG vertex: first 3 points -> clique 0,1,2; rest -> new
    mapg={}
    for i,v in enumerate(ident): mapg[v]=i
    nxt=n1
    for v in nodes:
        if v not in mapg:
            mapg[v]=nxt; nxt+=1
    for u,v in G.edges():
        a,b=mapg[u],mapg[v]
        if a!=b: nbr[a].add(b); nbr[b].add(a)
    return n,nbr
for m,q in [(12,3),(20,3)]:
    n,nbr=glue_join_pg(m,q); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("K9joinI_%d 3sum PG(2,%d) n=%d e=%d biconnected=%s coeff=%.4f"%(m,q,n,E,nx.is_biconnected(G),E/n**1.5), flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
