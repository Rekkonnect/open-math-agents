import sys, time, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from satF import solve_subgraph
import networkx as nx

def pg23_points_lines():
    vecs=[v for v in itertools.product(range(3),repeat=3) if any(v)]
    pts=set(); lines=set()
    for v in vecs:
        for i,x in enumerate(v):
            if x:
                inv=1 if x==1 else 2
                w=tuple((y*inv)%3 for y in v); pts.add(w); lines.add(w); break
    pts=sorted(pts); lines=sorted(lines)
    inc=[]
    for p in pts:
        for l in lines:
            if sum(p[k]*l[k] for k in range(3))%3==0: inc.append((p,l))
    return pts,lines,inc

pts,lines,inc=pg23_points_lines()
# 4-fold block design: points 13, blocks 4*13=52 copies
mult=4
n=len(pts)+mult*len(lines)
nbr=[set() for _ in range(n)]
line_id={l:i for i,l in enumerate(lines)}
pt_id={p:i for i,p in enumerate(pts)}
for p,l in inc:
    for k in range(mult):
        b=len(pts)+k*len(lines)+line_id[l]
        u=pt_id[p]
        nbr[u].add(b); nbr[b].add(u)
E=sum(len(s) for s in nbr)//2
print("4-fold PG(2,3) n",n,"e",E,"coeff",E/n**1.5, flush=True)
st=time.time(); mp=solve_subgraph(n,nbr)
print("  F",mp is not None,"time",round(time.time()-st,2), flush=True)
if mp: print("  mapping",mp, flush=True)
