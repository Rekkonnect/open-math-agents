"""Integer-scaled exhaustive check of the charging inequality:
15*S <= 45*C(n,2) - 10*L + 15*E_M + 9*M_3.
"""
from itertools import combinations

def check(adj,n):
    pairs=list(combinations(range(n),2))
    c_of={}; comp={}
    for u,v in pairs:
        C=adj[u]&adj[v]; c=C.bit_count(); c_of[(u,v)]=c
        cnt=0
        for z in range(n):
            if z==u or z==v: continue
            if (adj[z]&C).bit_count()>=2: cnt+=1
        comp[(u,v)]=cnt
    S=sum(c_of.values())
    L=sum(1 for p in pairs if c_of[p]<=2)
    M=[p for p in pairs if comp[p]>=2]
    M3=sum(1 for p in M if c_of[p]==3)
    E=sum(max(0,c_of[p]-3) for p in M)
    lhs=15*S; rhs=45*(n*(n-1)//2)-10*L+15*E+9*M3
    return lhs<=rhs, (S,L,len(M),M3,E,lhs,rhs)

def exhaustive(n):
    pairs=list(combinations(range(n),2)); bad=0; cnt=0
    for mask in range(1<<len(pairs)):
        adj=[0]*n; m=mask; i=0
        while m:
            if m&1:
                u,v=pairs[i]; adj[u]|=1<<v; adj[v]|=1<<u
            m>>=1; i+=1
        ok,info=check(adj,n); cnt+=1
        if not ok:
            bad+=1
            if bad<=3: print("FAIL",mask,info)
    print(f"n={n}: {cnt} graphs, integer-scaled failures={bad}")
for n in range(3,8): exhaustive(n)
