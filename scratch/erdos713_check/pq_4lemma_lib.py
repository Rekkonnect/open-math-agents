import sys, itertools
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from column_construct import label_sum, neg
F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
def add(*labs): return label_sum(F,list(labs))
def vlab(i): return verts[i]
WIT={}
def witnesses(tri):
    key=tuple(sorted(tri))
    if key in WIT: return WIT[key]
    C=adjS[tri[0]]&adjS[tri[1]]&adjS[tri[2]]
    w=tuple(k for k in range(N) if (C>>k)&1)
    WIT[key]=w; return w
def good(q,c,p4,pts,triples):
    if len(set(pts))!=10: return False
    P=set(pts); used=set()
    for tri in triples:
        w=[x for x in witnesses(tri) if x not in P and x not in used]
        if len(w)<2: return False
        used.add(w[0]); used.add(w[1])
    return len(used)==10
def one_param(T):
    for fi in range(4):
        f=T[fi]; rest=[T[j] for j in range(4) if j!=fi]
        for qi in range(3):
            q=rest[qi]
            for ci in range(3):
                if ci==qi: continue
                c=rest[ci]
                if add(vlab(q),vlab(c),vlab(f))==zero: continue
                p4=[x for x in rest if x!=q and x!=c][0]
                for e in range(N):
                    a=p4
                    b=idx[add(vlab(e),vlab(q),neg(F,vlab(p4)))]
                    p=idx[add(neg(F,vlab(e)),neg(F,vlab(q)))]
                    r=idx[add(neg(F,vlab(b)),neg(F,vlab(c)))]
                    s=idx[add(neg(F,vlab(e)),neg(F,vlab(r)))]
                    t=idx[add(neg(F,vlab(q)),neg(F,vlab(c)))]
                    pts=(q,c,f,p4,a,b,p,e,r,s,t)
                    triples=((a,b,p),(e,p,q),(b,c,r),(e,r,s),(a,s,t))
                    if good(q,c,p4,pts,triples): return (fi,qi,ci,e)
    return None
def passing_roles(T):
    for fi in range(4):
        f=T[fi]; rest=[T[j] for j in range(4) if j!=fi]
        for qi in range(3):
            q=rest[qi]
            for ci in range(3):
                if ci==qi: continue
                c=rest[ci]
                if add(vlab(q),vlab(c),vlab(f))==zero: continue
                p4=[x for x in rest if x!=q and x!=c][0]
                for e in range(N):
                    for b in range(N):
                        a=idx[add(vlab(e),vlab(q),neg(F,vlab(b)))]
                        p=idx[add(neg(F,vlab(e)),neg(F,vlab(q)))]
                        r=idx[add(neg(F,vlab(b)),neg(F,vlab(c)))]
                        s=idx[add(neg(F,vlab(e)),neg(F,vlab(r)))]
                        t=idx[add(neg(F,vlab(q)),neg(F,vlab(c)))]
                        pts=(q,c,f,p4,a,b,p,e,r,s,t)
                        triples=((a,b,p),(e,p,q),(b,c,r),(e,r,s),(a,s,t))
                        if good(q,c,p4,pts,triples): return (fi,qi,ci,e,b)
    return None
