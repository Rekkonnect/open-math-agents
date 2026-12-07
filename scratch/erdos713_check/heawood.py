import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
import networkx as nx
from satF import solve_subgraph

def blowup_graph(H,t):
    nodes=list(H.nodes()); idx={v:i for i,v in enumerate(nodes)}
    n=len(nodes)*t; nbr=[set() for _ in range(n)]
    def vid(v,s): return idx[v]*t+s
    for u,v in H.edges():
        for s in range(t):
            for r in range(t):
                nbr[vid(u,s)].add(vid(v,r)); nbr[vid(v,r)].add(vid(u,s))
    return n,nbr

H=nx.heawood_graph()
print("Heawood",H.number_of_nodes(),H.number_of_edges())
for t in (4,5):
    n,nbr=blowup_graph(H,t); E=sum(len(s) for s in nbr)//2
    print("t",t,"n",n,"e",E,"coeff",E/n**1.5)
    st=time.time(); m=solve_subgraph(n,nbr)
    print("  F",m is not None,"time",round(time.time()-st,2))
    if m: print("  mapping",m)
