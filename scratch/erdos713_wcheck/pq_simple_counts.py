import sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from itertools import combinations
for j in (2,3):
    F, verts, idx, adj, loops = build_pq(j)
    n=len(verts); A=[a & ~(1<<i) for i,a in enumerate(adj)]
    e=sum(a.bit_count() for a in A)//2
    ch={}; S=0
    for u,v in combinations(range(n),2):
        c=(A[u]&A[v]).bit_count(); ch[c]=ch.get(c,0)+1; S+=c
    print("Q",F.q,"n",n,"e_simple",e,"loops",len(loops),"codegrees",dict(sorted(ch.items())),"S",S)
    # completions and W
    W=0; M=0; L=0; M3=0
    for u,v in combinations(range(n),2):
        C=A[u]&A[v]; c=C.bit_count()
        if c<=2: L+=1
        nc=0
        for z in range(n):
            if z in (u,v): continue
            if (A[z]&C).bit_count()>=2: nc+=1
        if nc>=2:
            M+=1; W+=c
            if c==3: M3+=1
    print("   L",L,"M",M,"M3",M3,"W",W)
