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

for k in (8,10,12):
    for t in range(5,11):
        n,nbr=cycle_blowup(k,t)
        E=sum(len(s) for s in nbr)//2
        print("C%d blowup t=%d n=%d e=%d coeff=%.4f"%(k,t,n,E,E/n**1.5))
        st=time.time(); m=solve_subgraph(n,nbr)
        print("  F",m is not None,"time",round(time.time()-st,2))
        if m:
            print("  mapping",m); break
