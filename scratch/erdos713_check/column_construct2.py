import random, itertools, sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq import build_pq
from column_construct import label_sum, neg, common_witnesses

def try_construct(j, seed=0, trials=50000):
    F, verts, idx, adj, loops = build_pq(j)
    N=len(verts); adjS=[a & ~(1<<i) for i,a in enumerate(adj)]
    cols={}
    for i,v in enumerate(verts): cols.setdefault(v[0],[]).append(i)
    big=[c for c in cols.values() if len(c)>=4]
    C=big[0]
    found=None
    zero=(F.zero(),tuple(0 for _ in range(F.j-1)))
    for q,c_,f in itertools.combinations(C,3):
        if label_sum(F,[verts[q],verts[c_],verts[f]])!=zero:
            found=(q,c_,f); break
    q,c_,f=found
    print("Q",F.q,"qcf",verts[q],verts[c_],verts[f])
    rng=random.Random(seed)
    for trial in range(trials):
        b=rng.randrange(N); e=rng.randrange(N)
        lab_q,lab_c,lab_f=verts[q],verts[c_],verts[f]
        lab_b,lab_e=verts[b],verts[e]
        lab_a=label_sum(F,[lab_q,lab_e,neg(F,lab_b)])
        lab_p=label_sum(F,[neg(F,lab_q),neg(F,lab_e)])
        lab_r=label_sum(F,[neg(F,lab_b),neg(F,lab_c)])
        lab_s=label_sum(F,[lab_b,lab_c,neg(F,lab_e)])
        lab_t=label_sum(F,[neg(F,lab_q),neg(F,lab_c)])
        if any(x not in idx for x in (lab_a,lab_p,lab_r,lab_s,lab_t)): continue
        a,p,r,s,t=[idx[x] for x in (lab_a,lab_p,lab_r,lab_s,lab_t)]
        pts={q,c_,f,a,b,e,p,r,s,t}
        if len(pts)<10: continue
        triples=[(a,b,p),(e,p,q),(b,c_,r),(e,r,s),(a,s,t)]
        wits=[]; ok=True
        for tri in triples:
            W=[k for k in common_witnesses(F,verts,adjS,tri) if k not in pts]
            if len(W)<2: ok=False; break
            wits.append(W)
        if not ok: continue
        for choice in itertools.product(*[list(itertools.combinations(W,2)) for W in wits]):
            flat=[x for pair in choice for x in pair]
            if len(set(flat))==10 and not (set(flat)&pts):
                print("FOUND at trial",trial)
                print("points",[verts[i] for i in [q,c_,f,a,b,e,p,r,s,t]])
                print("witness pairs",[[verts[x] for x in pair] for pair in choice])
                return True
    print("not found")
    return False

for j in (3,):
    try_construct(j, seed=2, trials=20000)
