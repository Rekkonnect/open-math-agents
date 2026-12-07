import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph
from column_construct import label_sum

def find_line(F, verts, col):
    zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
    for tri in itertools.combinations(col,3):
        if label_sum(F,[verts[i] for i in tri])==zero:
            return tri
    return None

def pq_line_book(j, T, t):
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
L=find_line(F,verts,col_list[0])
print("line",L, flush=True)
for t in (2,3,4,5):
    n,nbr=pq_line_book(3,L,t); E=sum(len(s) for s in nbr)//2
    print("t",t,"n",n,"e",E, flush=True)
    st=time.time(); mp=solve_subgraph(n,nbr)
    print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
    if mp: print("  mapping",mp, flush=True)
