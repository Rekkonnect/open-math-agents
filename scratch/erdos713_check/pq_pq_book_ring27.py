import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph
from pq_pq_book_ring import pq_pq_book_ring
for j,m in [(3,12),(3,81)]:
    n,nbr=pq_pq_book_ring(j,m,(0,1,0,1,0,1)); E=sum(len(s) for s in nbr)//2
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i,s in enumerate(nbr):
        for j2 in s:
            if i<j2: G.add_edge(i,j2)
    print("Q",3**j,"M",m,"n",n,"e",E,"biconnected",nx.is_biconnected(G),"coeff",E/n**1.5, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
