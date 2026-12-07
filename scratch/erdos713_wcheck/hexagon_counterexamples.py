"""Checker: counterexamples to the literal quantitative linear-space hexagon lemma.

Only lines of size >= 3 can carry an F-triple, so the F search runs on the
long-line incidence structure; the 2-point lines are irrelevant to F.
"""
import itertools, sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, ag2, doily_gq22, gq24_from_schlafli, Incidence, find_hexagon, line_multiplicity_ok

FTRIPLES = [(0,1,2),(2,3,4),(4,5,6),(1,5,7),(8,3,7),(0,8,9)]

def check_linear_space(v, lines):
    seen=set()
    for L in lines:
        for x,y in itertools.combinations(sorted(set(L)),2):
            if (x,y) in seen: return False,('dup',x,y)
            seen.add((x,y))
    for x,y in itertools.combinations(range(v),2):
        if (x,y) not in seen: return False,('missing',x,y)
    return True,None

def stats(v, lines, name, t=4, search=True):
    ok,bad=check_linear_space(v,lines)
    b=len(lines); I=sum(len(L) for L in lines)
    sizes={}
    for L in lines: sizes[len(L)]=sizes.get(len(L),0)+1
    S2=sum(len(L)*(len(L)-1)//2 for L in lines if len(L)>=4)
    n=v+t*b; E=t*I
    W=t*S2 + sum((t*(t-1)//2)*len(L) for L in lines if len(L)>=4)
    print(f"{name}: v={v} b={b} I={I} sizes={sizes} linear={ok} I/v={I/v:.3f} E/n={E/n:.3f} coeff={E/n**1.5:.4f} long-pairs={S2} W/n^2={W/n**2:.5f}", flush=True)
    if not ok: print("  NOT LINEAR",bad, flush=True); return None
    if not search: return
    longlines=[L for L in lines if len(L)>=3]
    if len(longlines)!=len(lines):
        print(f"  (F search on {len(longlines)} long lines only)", flush=True)
    inc=Incidence(list(range(v)),longlines)
    st=time.time()
    res=find_hexagon(inc, limit=1, max_per_line=(t//2 if t%2==0 else None))
    dt=time.time()-st
    if res:
        Ts,Ls=res[0]; okm,cnt=line_multiplicity_ok(Ts,Ls,t)
        print(f"  t={t} F: FOUND multiplicity_ok={okm} groups={sorted(cnt.values())} ({dt:.2f}s)", flush=True)
    else:
        print(f"  t={t} F: NONE ({dt:.2f}s)", flush=True)
    return dict(v=v,b=b,I=I,S2=S2,n=n,E=E,W=W)

def near_pencil(v):
    big=tuple(range(v-1)); c=v-1
    lines=[big]+[(c,x) for x in big]
    return v,lines

def disjoint_4_lines(v,k):
    assert 4*k<=v
    lines=[tuple(range(4*i,4*i+4)) for i in range(k)]
    used=set()
    for L in lines:
        for x,y in itertools.combinations(L,2): used.add((x,y)); used.add((y,x))
    for x,y in itertools.combinations(range(v),2):
        if (x,y) not in used and (y,x) not in used:
            lines.append((x,y))
    return v,lines

def f_configuration():
    pts=set()
    for T in FTRIPLES: pts.update(T)
    assert len(pts)==10
    lines=[]; nxt=10
    for T in FTRIPLES:
        lines.append(tuple(sorted(T+(nxt,)))); nxt+=1
    v=nxt
    used=set()
    for L in lines:
        for x,y in itertools.combinations(L,2): used.add((x,y)); used.add((y,x))
    for x,y in itertools.combinations(range(v),2):
        if (x,y) not in used and (y,x) not in used:
            lines.append((x,y))
    return v,lines

if __name__=='__main__':
    print("=== near-pencil (t=4; the big line needs 12 copies, so no F) ===")
    for v in (8,10,15,30):
        stats(*near_pencil(v), f"near-pencil v={v}", search=(v<=10))
    print("\n=== disjoint 4-lines (F needs six distinct long lines; disjoint lines cannot meet) ===")
    for v,k in ((20,5),(40,10),(100,25)):
        stats(*disjoint_4_lines(v,k), f"disjoint-4 v={v} k={k}", search=(v<=40))
    print("\n=== F configuration padded to 4-lines (should contain F) ===")
    stats(*f_configuration(), "F-config padded")
    print("\n=== design families ===")
    pts,lines=pg2(3); stats(len(pts),lines,"PG(2,3)")
    # AG(2,4) is over GF(4), not Z/4; see ag24.py for the correct construction.
    pts,lines=ag2(5); stats(len(pts),lines,"AG(2,5)")
    # GQ(2,2)/GQ(2,4) are partial linear spaces of line size 3; shown for the table only.
    pts,lines=pg2(3); keep=[p for p in pts if p!=0]; idx={p:i for i,p in enumerate(keep)}
    tl=[]
    for L in lines:
        L2=[idx[p] for p in L if p!=0]
        if len(L2)>=2: tl.append(tuple(sorted(L2)))
    stats(len(keep),tl,"truncated PG(2,3)")
    pts,lines=doily_gq22(); stats(len(pts),lines,"GQ(2,2)")
    pts,lines=gq24_from_schlafli(r"scratch\erdos713_check\schlafli_gq24.py"); stats(len(pts),lines,"GQ(2,4)")

