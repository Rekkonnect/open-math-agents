import sys, itertools, random, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from column_construct import label_sum, neg

F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
def add(*labs):
    return label_sum(F,list(labs))
def sub(a,b): return add(a,neg(F,b))
def vlab(i): return verts[i]

def witnesses(tri):
    C=adjS[tri[0]]&adjS[tri[1]]&adjS[tri[2]]
    return [k for k in range(N) if (C>>k)&1]

def passing_e(T):
    # try all choices q,c,f in T with f != -q-c, p4 the remaining
    good=[]
    for q,c,f in itertools.permutations(T,3):
        if add(vlab(q),vlab(c),vlab(f))==zero:
            continue
        p4=[x for x in T if x not in (q,c,f)][0]
        # e ranges over all vertices
        for e in range(N):
            a=p4
            b=idx[add(vlab(e),vlab(q),neg(F,vlab(p4)))]
            p=idx[add(neg(F,vlab(e)),neg(F,vlab(q)))]
            r=idx[add(neg(F,vlab(b)),neg(F,vlab(c)))]
            s=idx[add(neg(F,vlab(e)),neg(F,vlab(r)))]
            t=idx[add(neg(F,vlab(q)),neg(F,vlab(c)))]
            pts={q,c,f,p4,a,b,p,e,r,s,t}
            # a=p4, so pts has 10 if all distinct
            if len(pts)!=10: continue
            triples=[(a,b,p),(e,p,q),(b,c,r),(e,r,s),(a,s,t)]
            W=[]
            ok=True
            for tri in triples:
                w=[x for x in witnesses(tri) if x not in pts]
                if len(w)<2: ok=False; break
                W.append(w)
            if not ok: continue
            for choice in itertools.product(*[list(itertools.combinations(w,2)) for w in W]):
                flat=[x for pair in choice for x in pair]
                if len(set(flat))==10 and not (set(flat)&pts):
                    good.append((q,c,f,p4,e)); break
            if good: break
        if good: break
    return good

rng=random.Random(3)
for trial in range(5):
    T=rng.sample(range(N),4)
    st=time.time(); g=passing_e(T)
    print("trial",trial,"T",T,"passing e",len(g),"sample",g[:1],"time",round(time.time()-st,2), flush=True)
