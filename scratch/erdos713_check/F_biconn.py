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
print("F n,m",F.number_of_nodes(),F.number_of_edges())
print("2-connected?",nx.is_biconnected(F))
print("cut vertices",list(nx.articulation_points(F)))
print("min degree",min(dict(F.degree()).values()))
