import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def pg2q(q):
    # projective plane PG(2,q) for prime q
    vecs=[v for v in itertools.product(range(q),repeat=3) if any(v)]
    pts=set(); lines=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=pow(x,-1,q)
                w=tuple((y*inv)%q for y in v)
                pts.add(w); lines.add(w); break
    pts=sorted(pts); lines=sorted(lines)
    G=nx.Graph()
    for i,p in enumerate(pts): G.add_node(('p',i))
    for j,l in enumerate(lines): G.add_node(('l',j))
    for i,p in enumerate(pts):
        for j,l in enumerate(lines):
            if sum(p[k]*l[k] for k in range(3))%q==0:
                G.add_edge(('p',i),('l',j))
    return G
def k24_3sum(dense, dense_vertices, k=3):
    nodes=list(dense.nodes()); base={v:i for i,v in enumerate(nodes)}
    n=len(nodes)+2+(4-k); nbr=[set() for _ in range(n)]
    for u,v in dense.edges():
        a,b=base[u],base[v]; nbr[a].add(b); nbr[b].add(a)
    x0=len(nodes); x1=len(nodes)+1; ys=[]
    for i in range(4):
        if i<k: ys.append(base[dense_vertices[i]])
        else: ys.append(len(nodes)+2+(i-k))
    for x in (x0,x1):
        for y in ys:
            nbr[x].add(y); nbr[y].add(x)
    return n,nbr
for q in (5,):
    G=pg2q(q); pts=[v for v in G.nodes() if v[0]=='p']
    print("PG(2,%d) n=%d m=%d"%(q,G.number_of_nodes(),G.number_of_edges()), flush=True)
    n,nbr=k24_3sum(G,pts[:3],3); E=sum(len(s) for s in nbr)//2
    print("K24 3sum q",q,"n",n,"e",E,"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)

