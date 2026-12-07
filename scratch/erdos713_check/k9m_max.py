import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def k9m(m):
    # parts A=0..8 (9), B=9..9+m-1
    n=9+m; nbr=[set() for _ in range(n)]
    for a in range(9):
        for b in range(9,9+m):
            nbr[a].add(b); nbr[b].add(a)
    return n,nbr

# K_{9,14}, add an edge within the B side
n,nbr=k9m(14)
E=sum(len(s) for s in nbr)//2
print("K9,14 n",n,"e",E,"coeff",E/n**1.5)
for (u,v) in [(9,10),(9,20),(15,20)]:
    nb=[set(s) for s in nbr]; nb[u].add(v); nb[v].add(u)
    E2=sum(len(s) for s in nb)//2
    st=time.time(); m=solve_subgraph(n,nb)
    print("add B-edge",u,v,"e",E2,"F",m is not None,"time",round(time.time()-st,2))
    if m: print("  mapping",m)
# add edge within A side
for (u,v) in [(0,1),(0,8)]:
    nb=[set(s) for s in nbr]; nb[u].add(v); nb[v].add(u)
    E2=sum(len(s) for s in nb)//2
    st=time.time(); m=solve_subgraph(n,nb)
    print("add A-edge",u,v,"e",E2,"F",m is not None,"time",round(time.time()-st,2))
    if m: print("  mapping",m)
