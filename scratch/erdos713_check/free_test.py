import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from pq import build_pq

def build_F():
    triples=["abp","epq","qcf","bcr","ers","ast"]
    pts=sorted(set("".join(triples)))
    G=nx.Graph()
    G.add_nodes_from(pts)
    for k,t in enumerate(triples):
        for s in range(2):
            w=f"w{k}{s}"
            G.add_node(w)
            for p in t:
                G.add_edge(w,p)
    return G, triples, pts

F,triples,pts=build_F()
print("F",F.number_of_nodes(),F.number_of_edges(), sorted(dict(F.degree()).values()))

for j in (2,3):
    Fq, verts, idx, adj, loops = build_pq(j)
    n=len(verts)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    for i,a in enumerate(adj):
        a &= ~(1<<i)
        for k in range(n):
            if (a>>k)&1 and i<k:
                G.add_edge(i,k)
    print("P_Q",Fq.q,"n",G.number_of_nodes(),"m",G.number_of_edges())
    t=time.time()
    GM=nx.algorithms.isomorphism.GraphMatcher(G,F)
    r=GM.subgraph_is_isomorphic()
    print("  F subgraph?",r,"time",time.time()-t)
    if r:
        # print mapping
        print("  mapping",GM.mapping)
