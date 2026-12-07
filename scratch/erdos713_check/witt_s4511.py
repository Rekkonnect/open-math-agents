import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

# Witt design S(4,5,11) from the six cyclic support representatives (1-based -> 0-based)
base=[{2,6,7,8,10},{3,4,9,10,11},{1,5,8,9,11},{1,2,8,10,11},{2,3,5,7,9},{3,5,8,10,11}]
base=[{x-1 for x in s} for s in base]
blocks=set()
for s in base:
    for t in range(11):
        blocks.add(frozenset((x+t)%11 for x in s))
blocks=sorted(blocks,key=lambda s:tuple(sorted(s)))
print("blocks",len(blocks), flush=True)
# verify 4-design: each 4-subset in exactly one block
from collections import Counter
cnt=Counter()
for b in blocks:
    for q in itertools.combinations(sorted(b),4): cnt[q]+=1
print("4-subsets",len(cnt),"counts",set(cnt.values()), flush=True)
# incidence graph
pts=list(range(11)); nb=len(blocks)
n=11+nb; nbr=[set() for _ in range(n)]
for j,b in enumerate(blocks):
    v=11+j
    for p in b:
        nbr[p].add(v); nbr[v].add(p)
E=sum(len(s) for s in nbr)//2
print("Witt incidence n",n,"e",E,"coeff",E/n**1.5, flush=True)
st=time.time(); mp=solve_subgraph(n,nbr)
print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
if mp: print("  mapping",mp, flush=True)
