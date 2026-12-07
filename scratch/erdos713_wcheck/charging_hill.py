"""Checker hill-climb for the finite charging inequality (A)."""
import random, itertools, sys, math

def analyze(adj, n):
    pairs = list(itertools.combinations(range(n),2))
    c_of=[]; comp=[]
    S=0; L=0; M=0; M3=0; W=0; excess=0
    for (u,v) in pairs:
        C=adj[u]&adj[v]; c=C.bit_count(); c_of.append(c); S+=c
        if c<=2: L+=1
        cnt=0
        zbits=0
        for z in range(n):
            if z==u or z==v: continue
            if (adj[z]&C).bit_count()>=2: cnt+=1
        comp.append(cnt)
        if cnt>=2:
            M+=1; W+=c
            if c>3: excess+=c-3
            if c==3: M3+=1
    rhs=3*(n*(n-1)//2) - (2.0/3.0)*L + excess + (3.0/5.0)*M3
    return S, L, M, M3, W, excess, rhs, S-rhs

def random_graph(n, p, rng):
    adj=[0]*n
    for u,v in itertools.combinations(range(n),2):
        if rng.random()<p:
            adj[u]|=1<<v; adj[v]|=1<<u
    return adj

def hill(n, iters, seed, p=0.5):
    rng=random.Random(seed)
    adj=random_graph(n,p,rng)
    best=analyze(adj,n); bestadj=adj[:]
    T=1.0
    for it in range(iters):
        u,v=rng.sample(range(n),2)
        adj[u]^=1<<v; adj[v]^=1<<u
        cur=analyze(adj,n)
        if cur[7]>=best[7] or rng.random()<math.exp((cur[7]-best[7])/max(T,1e-9)):
            if cur[7]>best[7]:
                best=cur; bestadj=adj[:]
        else:
            adj[u]^=1<<v; adj[v]^=1<<u
        T*=0.9995
        if T<1e-6: T=1e-6
    return best,bestadj

if __name__=='__main__':
    for n in (8,9,10,11,12,13,14):
        best=None; ba=None
        for seed in range(8):
            b,a=hill(n, 4000, seed*100+n, p=0.5)
            if best is None or b[7]>best[7]: best=b; ba=a
        print("n",n,"best violation",round(best[7],4),"S",best[0],"L",best[1],"M",best[2],"M3",best[3],"W",best[4],"excess",best[5],"rhs",round(best[6],2), flush=True)
