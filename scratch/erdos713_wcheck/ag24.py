import itertools, sys
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok

# GF(4) = {0,1,a,a+1}, a^2 = a+1.  Encode 0,1,2=a,3=a+1.
def add(x,y):
    return x^y  # XOR is addition in GF(4) with this encoding (0,1,a,a+1)
def mul(x,y):
    if x==0 or y==0: return 0
    # log table with primitive element a=2: 2^0=1, 2^1=2, 2^2=3, 2^3=1
    log={1:0,2:1,3:2}
    exp={0:1,1:2,2:3}
    return exp[(log[x]+log[y])%3]

def ag2_gf4():
    pts=[(x,y) for x in range(4) for y in range(4)]
    idx={p:i for i,p in enumerate(pts)}
    lines=[]
    for m in range(4):
        for b in range(4):
            lines.append(tuple(idx[(x, add(mul(m,x),b))] for x in range(4)))
    for c in range(4):
        lines.append(tuple(idx[(c,y)] for y in range(4)))
    return list(range(16)), lines

pts,lines=ag2_gf4()
# linearity
seen=set(); ok=True
for L in lines:
    for x,y in itertools.combinations(L,2):
        if (x,y) in seen: ok=False; print("dup",x,y)
        seen.add((x,y))
print("v",len(pts),"b",len(lines),"linear",ok and len(seen)==16*15//2,"I",sum(len(L) for L in lines),"I/v",sum(len(L) for L in lines)/16)
inc=Incidence(pts,lines)
res=find_hexagon(inc,limit=1,max_per_line=2)
print("F at t=4:", bool(res))
if res: print([sorted(t) for t in res[0][0]])
