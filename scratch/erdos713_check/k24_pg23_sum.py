import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def pg23():
    vecs=[v for v in itertools.product(range(3),repeat=3) if any(v)]
    pts=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=1 if x==1 else 2
                pts.add(tuple((y*inv)%3 for y in v)); break
    pts=sorted(pts); lines=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=1 if x==1 else 2
                lines.add(tuple((y*inv)%3 for y in v)); break
    lines=sorted(lines); G=nx.Graph()
    for i,p in enumerate(pts): G.add_node(('p',i))
    for j,l in enumerate(lines): G.add_node(('l',j))
    for i,p in enumerate(pts):
        for j,l in enumerate(lines):
            if sum(p[k]*l[k] for k in range(3))%3==0:
                G.add_edge(('p',i),('l',j))
    return G,pts,lines

G,pts,lines=pg23()
print("PG(2,3) n,m",G.number_of_nodes(),G.number_of_edges(), flush=True)
def k24_3sum(dense, dense_vertices, k=3):
    nodes=list(dense.nodes()); base={v:i for i,v in enumerate(nodes)}
    n=len(nodes)+2+(4-k)
    nbr=[set() for _ in range(n)]
    for u,v in dense.edges():
        a,b=base[u],base[v]; nbr[a].add(b); nbr[b].add(a)
    x0=len(nodes); x1=len(nodes)+1
    ys=[]
    for i in range(4):
        if i<k: ys.append(base[dense_vertices[i]])
        else: ys.append(len(nodes)+2+(i-k))
    for x in (x0,x1):
        for y in ys:
            nbr[x].add(y); nbr[y].add(x)
    return n,nbr
pts_nodes=[v for v in G.nodes() if v[0]=='p']
for dense_vertices in [pts_nodes[:3], pts_nodes[3:6]]:
    n,nbr=k24_3sum(G,dense_vertices,3); E=sum(len(s) for s in nbr)//2
    print("K24 3sum PG23 vertices",dense_vertices,"n",n,"e",E,"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
