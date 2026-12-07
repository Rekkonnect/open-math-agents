import sys, json
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
# F graph
triples=["abp","epq","qcf","bcr","ers","ast"]
pts=sorted(set("".join(triples)))
wits=[f"w{k}{s}" for k in range(6) for s in range(2)]
fv=pts+wits
Fedges=set()
for k,t in enumerate(triples):
    for s in range(2):
        w=f"w{k}{s}"
        for p in t: Fedges.add((w,p))
F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
mappings=json.load(open(r"scratch\erdos713_check\q27_4lemma_unresolved_sat_mappings.json"))
ok=0
for item in mappings:
    T=item["T"]; mp=item["mapping"]
    n=N+2
    # host adjacency: P_27 plus two outside vertices N,N+1 adjacent to T
    def has(u,v):
        if u>=N:
            return v in T
        if v>=N:
            return u in T
        return bool((adjS[u]>>v)&1)
    vals=list(mp.values())
    if len(set(vals))!=22: print("NOT INJECTIVE",T); continue
    good=True
    for (a,b) in Fedges:
        if not has(mp[a],mp[b]): good=False; break
    if good: ok+=1
    else: print("BAD MAPPING",T)
print("verified mappings",ok,"/",len(mappings))
