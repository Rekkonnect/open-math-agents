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
for cut in [('a','s')]:
    H=F.copy(); H.remove_nodes_from(cut)
    comps=list(nx.connected_components(H))
    print("cut",cut,"components",[sorted(c) for c in comps], "sizes",[len(c) for c in comps])
