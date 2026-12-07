import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph
from column_construct import label_sum

def pq_spread_book_T(j, T, t):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    n=N+t
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(t)]
    for k in range(t):
        w=N+k
        for u in T:
            nbr[w].add(u); nbr[u].add(w)
    return n,nbr

F, verts, idx, adj, loops = build_pq(3)
cols={}
for i,v in enumerate(verts): cols.setdefault(v[0],[]).append(i)
col_list=list(cols.values())
zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
# find non-collinear triple in col0
tri=None
for t3 in itertools.combinations(col_list[0],3):
    if label_sum(F,[verts[i] for i in t3])!=zero:
        tri=t3; break
print("noncollinear triple",tri)
cases=[]
cases.append(("3noncol+1", list(tri)+[col_list[1][0]]))
cases.append(("2+1+1", [col_list[0][0],col_list[0][1],col_list[1][0],col_list[2][0]]))
cases.append(("2+2 other", [col_list[0][0],col_list[0][1],col_list[1][0],col_list[1][1]]))
for name,T in cases:
    n,nbr=pq_spread_book_T(3,T,2); E=sum(len(s) for s in nbr)//2
    print(name,"T",T,"n",n,"e",E, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
