import sys, time, random
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9m_plus_internal(m, p, seed=0, side='B'):
    n=9+m; nbr=[set() for _ in range(n)]
    for a in range(9):
        for b in range(9,9+m):
            nbr[a].add(b); nbr[b].add(a)
    rng=random.Random(seed)
    if side=='B':
        verts=list(range(9,9+m))
    else:
        verts=list(range(9))
    for i in range(len(verts)):
        for j in range(i+1,len(verts)):
            if rng.random()<p:
                u,v=verts[i],verts[j]; nbr[u].add(v); nbr[v].add(u)
    return n,nbr

for m in (14,):
    for p in (0.1,0.2,0.3,0.5):
        n,nbr=k9m_plus_internal(m,p,seed=1)
        E=sum(len(s) for s in nbr)//2
        print("m",m,"p",p,"n",n,"e",E,"coeff",E/n**1.5)
        st=time.time(); mp=solve_subgraph(n,nbr)
        print("  F",mp is not None,"time",round(time.time()-st,2))
        if mp: print("  mapping",mp)
