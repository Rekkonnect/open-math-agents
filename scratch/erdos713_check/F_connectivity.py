import networkx as nx
def build_F():
    triples=["abp","epq","qcf","bcr","ers","ast"]
    pts=sorted(set("".join(triples)))
    G=nx.Graph(); G.add_nodes_from(pts)
    for k,t in enumerate(triples):
        for s in range(2):
            w=f"w{k}{s}"; G.add_node(w)
            for p in t: G.add_edge(w,p)
    return G
F=build_F()
print("node connectivity",nx.node_connectivity(F))
print("edge connectivity",nx.edge_connectivity(F))
# find a 2-cut if any
import itertools
cuts=[]
for pair in itertools.combinations(F.nodes(),2):
    H=F.copy(); H.remove_nodes_from(pair)
    if nx.number_connected_components(H)>1:
        cuts.append(pair); break
print("2-cut example",cuts[:1])
