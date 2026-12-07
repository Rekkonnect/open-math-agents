import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph

def witt_blocks():
    base=[{2,6,7,8,10},{3,4,9,10,11},{1,5,8,9,11},{1,2,8,10,11},{2,3,5,7,9},{3,5,8,10,11}]
    base=[{x-1 for x in s} for s in base]
    blocks=set()
    for s in base:
        for t in range(11): blocks.add(frozenset((x+t)%11 for x in s))
    return sorted(blocks,key=lambda s:tuple(sorted(s)))

def witt_graph():
    blocks=witt_blocks(); n=11+len(blocks); nbr=[set() for _ in range(n)]
    for j,b in enumerate(blocks):
        v=11+j
        for p in b: nbr[p].add(v); nbr[v].add(p)
    return n,nbr,list(range(11))

def k24_3sum(dense_n,dense_nbr,dense_vertices,k=3):
    n=dense_n+2+(4-k); nbr=[set(s) for s in dense_nbr]+[set() for _ in range(n-dense_n)]
    x0=dense_n; x1=dense_n+1; ys=[]
    for i in range(4):
        if i<k: ys.append(dense_vertices[i])
        else: ys.append(dense_n+2+(i-k))
    for x in (x0,x1):
        for y in ys: nbr[x].add(y); nbr[y].add(x)
    return n,nbr
n0,nbr0,pts=witt_graph()
n,nbr=k24_3sum(n0,nbr0,pts[:3]); E=sum(len(s) for s in nbr)//2
print("Witt + K24 3sum n",n,"e",E,"coeff",E/n**1.5, flush=True)
st=time.time(); mp=solve_subgraph(n,nbr); print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)

# join of two K_{9,12} books
def k9m(m):
    n=9+m; nbr=[set() for _ in range(n)]
    for i in range(9):
        for j in range(9,n): nbr[i].add(j); nbr[j].add(i)
    return n,nbr
n1,nb1=k9m(12); n2,nb2=k9m(12)
n=n1+n2; nbr=[set(s) for s in nb1]+[set(s) for s in nb2]
for i in range(n1):
    for j in range(n1,n): nbr[i].add(j); nbr[j].add(i)
E=sum(len(s) for s in nbr)//2
print("K9,12 join K9,12 n",n,"e",E,"coeff",E/n**1.5, flush=True)
st=time.time(); mp=solve_subgraph(n,nbr); print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
