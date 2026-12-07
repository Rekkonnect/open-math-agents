import sys, itertools, time
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from column_construct import label_sum, neg
F, verts, idx, adj, loops = build_pq(3)
N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
def add(*labs): return label_sum(F,list(labs))
def vlab(i): return verts[i]
def col(i): return verts[i][0]
def witnesses(tri):
    C=adjS[tri[0]]&adjS[tri[1]]&adjS[tri[2]]
    return [k for k in range(N) if (C>>k)&1]
def passing_e(T):
    for q,c,f in itertools.permutations(T,3):
        if add(vlab(q),vlab(c),vlab(f))==zero: continue
        p4=[x for x in T if x not in (q,c,f)][0]
        for e in range(N):
            a=p4
            b=idx[add(vlab(e),vlab(q),neg(F,vlab(p4)))]
            p=idx[add(neg(F,vlab(e)),neg(F,vlab(q)))]
            r=idx[add(neg(F,vlab(b)),neg(F,vlab(c)))]
            s=idx[add(neg(F,vlab(e)),neg(F,vlab(r)))]
            t=idx[add(neg(F,vlab(q)),neg(F,vlab(c)))]
            pts={q,c,f,p4,a,b,p,e,r,s,t}
            if len(pts)!=10: continue
            triples=[(a,b,p),(e,p,q),(b,c,r),(e,r,s),(a,s,t)]
            W=[]; ok=True
            for tri in triples:
                w=[x for x in witnesses(tri) if x not in pts]
                if len(w)<2: ok=False; break
                W.append(w)
            if not ok: continue
            for choice in itertools.product(*[list(itertools.combinations(w,2)) for w in W]):
                flat=[x for pair in choice for x in pair]
                if len(set(flat))==10 and not (set(flat)&pts):
                    return True
    return False
rest=list(range(1,N)); bad=0; cnt=0; skipped=0; t0=time.time()
c0=col(0)
for comb in itertools.combinations(rest,3):
    T=[0]+list(comb)
    if all(col(x)==c0 for x in T):
        skipped+=1; continue
    cnt+=1
    if not passing_e(T):
        bad+=1; print("FAIL",T, flush=True)
        if bad>5: break
    if cnt%200000==0:
        print("checked",cnt,"skipped",skipped,"bad",bad,"time",round(time.time()-t0,1), flush=True)
print("DONE checked",cnt,"skipped",skipped,"bad",bad,"time",round(time.time()-t0,1), flush=True)
