import sys, itertools, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from column_construct import label_sum, neg
F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
def add(*labs): return label_sum(F,list(labs))
def vlab(i): return verts[i]
def witnesses(tri):
    C=adjS[tri[0]]&adjS[tri[1]]&adjS[tri[2]]
    return [k for k in range(N) if (C>>k)&1]
def check_pts(q,c,p4,pts,triples):
    if len(set(pts))!=10: return False
    W=[]; P=set(pts)
    for tri in triples:
        w=[x for x in witnesses(tri) if x not in P]
        if len(w)<2: return False
        W.append(w)
    for choice in itertools.product(*[list(itertools.combinations(w,2)) for w in W]):
        flat=[x for pair in choice for x in pair]
        if len(set(flat))==10 and not (set(flat)&P): return True
    return False
def passing_roles(T):
    for q,c,f in itertools.permutations(T,3):
        if add(vlab(q),vlab(c),vlab(f))==zero: continue
        p4=[x for x in T if x not in (q,c,f)][0]
        for e in range(N):
            for b in range(N):
                a=idx[add(vlab(e),vlab(q),neg(F,vlab(b)))]
                p=idx[add(neg(F,vlab(e)),neg(F,vlab(q)))]
                r=idx[add(neg(F,vlab(b)),neg(F,vlab(c)))]
                s=idx[add(neg(F,vlab(e)),neg(F,vlab(r)))]
                t=idx[add(neg(F,vlab(q)),neg(F,vlab(c)))]
                pts={q,c,f,p4,a,b,p,e,r,s,t}
                if len(pts)!=10: continue
                triples=[(a,b,p),(e,p,q),(b,c,r),(e,r,s),(a,s,t)]
                if check_pts(q,c,p4,pts,triples):
                    return True
    return False
for T in ([0,1,2,3],[0,1,83,164],[0,1,9,10],[0,9,18,27]):
    st=time.time(); r=passing_roles(T); print(T,r,"time",round(time.time()-st,2), flush=True)
