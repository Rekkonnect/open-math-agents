import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from satF import solve_subgraph

def pq_books(j, m_per_col):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    cols={}
    for i,v in enumerate(verts): cols.setdefault(v[0],[]).append(i)
    n=N + m_per_col*len(cols)
    nbr=[set(k for k in range(N) if (adjS[i]>>k)&1) for i in range(N)] + [set() for _ in range(n-N)]
    w=N
    for C in cols.values():
        for _ in range(m_per_col):
            for u in C:
                nbr[w].add(u); nbr[u].add(w)
            w+=1
    return n,nbr

for j in (2,):
    for m in (1,2,3):
        n,nbr=pq_books(j,m)
        E=sum(len(s) for s in nbr)//2
        print("Q",3**j,"m_per_col",m,"n",n,"e",E,"coeff",E/n**1.5)
        st=time.time(); mp=solve_subgraph(n,nbr)
        print("  F",mp is not None,"time",round(time.time()-st,2))
        if mp: print("  mapping",mp)
