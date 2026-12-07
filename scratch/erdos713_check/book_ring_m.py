import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph
from book_ring import book_ring

for m in (14,20):
    n,nbr=book_ring(3,m); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j in s:
            if i<j: G.add_edge(i,j)
    print("ring k=3 m",m,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
