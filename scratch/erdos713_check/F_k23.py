import networkx as nx
triples=["abp","epq","qcf","bcr","ers","ast"]
pts=sorted(set("".join(triples)))
F=nx.Graph(); F.add_nodes_from(pts)
for k,t in enumerate(triples):
    for s in range(2):
        w=f"w{k}{s}"; F.add_node(w)
        for p in t: F.add_edge(w,p)
K23=nx.complete_bipartite_graph(2,3)
print("K23 subgraph of F?", nx.algorithms.isomorphism.GraphMatcher(F,K23).subgraph_is_isomorphic())
print("K23 has",K23.number_of_nodes(),"vertices; F has",F.number_of_nodes())
print("K23 is F-free (fewer than 22 vertices)")
