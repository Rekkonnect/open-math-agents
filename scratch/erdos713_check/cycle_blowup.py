import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def cycle_blowup(k, t):
    N=k*t
    nbr=[set() for _ in range(N)]
    def vid(v,s): return v*t+s
    for v in range(k):
        w=(v+1)%k
        for s in range(t):
            for r in range(t):
                nbr[vid(v,s)].add(vid(w,r))
                nbr[vid(w,r)].add(vid(v,s))
    return N,nbr

for t in (5,6,7,8,9):
    n,nbr=cycle_blowup(6,t)
    E=sum(len(s) for s in nbr)//2
    print("C6 blowup t",t,"n",n,"e",E,"coeff",E/n**1.5)
    st=time.time(); m=solve_subgraph(n,nbr)
    print("  F",m is not None,"time",round(time.time()-st,2))
    if m:
        print("  mapping",m); break
