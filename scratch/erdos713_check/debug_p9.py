import sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq, popcount
from itertools import combinations
F, verts, idx, adj, loops = build_pq(2)
n=len(verts)
# clear loops
adjS = [a & ~(1<<i) for i,a in enumerate(adj)]
print("loops", loops)
print("degree simple", sorted(set(popcount(a) for a in adjS)), "edges", sum(popcount(a) for a in adjS)//2)
c_hist={}; comp_hist={}
W=0;L=0;M=0;M3=0
examples=[]
for u,v in combinations(range(n),2):
    C=adjS[u]&adjS[v]
    c=popcount(C)
    c_hist[c]=c_hist.get(c,0)+1
    if c<=2: L+=1
    ncomp=0; zs=[]
    for z in range(n):
        if z==u or z==v: continue
        if popcount(adjS[z]&C)>=2:
            ncomp+=1; zs.append(z)
    comp_hist[ncomp]=comp_hist.get(ncomp,0)+1
    if ncomp>=2:
        M+=1; W+=c
        if c==3: M3+=1
    if c==3 and ncomp==1 and len(examples)<5:
        examples.append((u,v,C,zs))
print("c_hist",dict(sorted(c_hist.items())))
print("comp_hist",dict(sorted(comp_hist.items())))
print("L,M,M3,W",L,M,M3,W,"n2",n*n,"W/n2",W/(n*n))
for e in examples[:2]:
    u,v,C,zs=e
    print("pair",verts[u],verts[v],"C",[verts[k] for k in range(n) if (C>>k)&1],"comps",[verts[z] for z in zs])
