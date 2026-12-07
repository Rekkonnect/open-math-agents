import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq, popcount
from itertools import combinations
F, verts, idx, adj, loops = build_pq(3)
n=len(verts)
adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
t=time.time()
deg=[popcount(a) for a in adjS]
print("Q",F.q,"n",n,"loops",len(loops),"edges",sum(deg)//2,"degset",sorted(set(deg)))
c_hist={}; comp_hist={}; S=0;L=0;M=0;M3=0;W=0;excess=0
for u,v in combinations(range(n),2):
    C=adjS[u]&adjS[v]
    c=popcount(C); c_hist[c]=c_hist.get(c,0)+1; S+=c
    if c<=2: L+=1
    nc=0
    for z in range(n):
        if z==u or z==v: continue
        if popcount(adjS[z]&C)>=2: nc+=1
    comp_hist[nc]=comp_hist.get(nc,0)+1
    if nc>=2:
        M+=1; W+=c
        if c==3: M3+=1
        if c>3: excess+=c-3
print("c_hist",dict(sorted(c_hist.items())))
print("comp_hist",dict(sorted(comp_hist.items())))
print("S",S,"L",L,"M",M,"M3",M3,"excess",excess,"W",W,"n2",n*n,"W/n2",W/n**2)
rhs=3*(n*(n-1)//2)-(2/3)*L+excess+(3/5)*M3
print("3C",3*(n*(n-1)//2),"rhs",rhs,"S<=rhs",S<=rhs)
print("elapsed",time.time()-t)
