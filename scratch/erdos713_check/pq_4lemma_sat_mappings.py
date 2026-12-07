import sys, json, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph
summary=json.load(open(r"scratch\erdos713_check\q27_4lemma_certificate.json"))
unres=summary["unresolved_list"]
F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
def book(T,t=2):
    n=N+t; nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(t)]
    for k in range(t):
        w=N+k
        for u in T: nbr[w].add(u); nbr[u].add(w)
    return n,nbr
out=[]
for T in unres:
    n,nbr=book(T,2); mp=solve_subgraph(n,nbr)
    print("T",T,"F",mp is not None, flush=True)
    out.append({"T":T,"mapping":mp})
json.dump(out,open(r"scratch\erdos713_check\q27_4lemma_unresolved_sat_mappings.json","w"),indent=1)
print("saved",len(out))
