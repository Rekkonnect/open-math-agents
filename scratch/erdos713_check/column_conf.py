import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

F, verts, idx, adj, loops = build_pq(2)
N=len(verts)
adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
# group vertices by column (first field element)
cols={}
for i,v in enumerate(verts):
    cols.setdefault(v[0],[]).append(i)
print("columns sizes", sorted(len(c) for c in cols.values()))

def test_outside(neighs, label):
    m=len(neighs)
    n=N+m
    nbr=[set(j for j in range(N) if (adjS[i]>>j)&1) for i in range(N)]+[set() for _ in range(m)]
    for k,S in enumerate(neighs):
        w=N+k
        for u in S:
            nbr[w].add(u); nbr[u].add(w)
    t=time.time()
    mp=solve_subgraph(n,nbr)
    print(label,"m",m,"F",mp is not None,"time",round(time.time()-t,2))
    return mp

# 6 neighbours in distinct columns
col_list=list(cols.values())
S1=[cols[k][0] for k in list(cols.keys())[:6]]
test_outside([S1], "6 distinct columns")
# 6 neighbours in one column
S2=cols[list(cols.keys())[0]][:6]
test_outside([S2], "6 in one column")
# two outside vertices with 4 common core neighbours in one column
C=cols[list(cols.keys())[0]][:4]
test_outside([C,C], "two outside, 4 common same column")
# two outside vertices with 3 common core neighbours in one column
C3=cols[list(cols.keys())[0]][:3]
test_outside([C3,C3], "two outside, 3 common same column")
