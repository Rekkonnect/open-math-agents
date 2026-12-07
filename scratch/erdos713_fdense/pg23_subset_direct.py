import itertools
lines = [(1,4,7,10),(0,4,5,6),(3,4,9,11),(2,4,8,12),(0,1,2,3),(1,6,9,12),(0,10,11,12)]
# all 3-subsets of each line
triples=[]
for li,L in enumerate(lines):
    for T in itertools.combinations(L,3):
        triples.append((frozenset(T),li))
print("triples",len(triples))
# F pattern intersection graph on 6 triples: 6-cycle + two opposite chords,
# with each triple pairwise intersecting at most one point and the 8 specified edges.
# Use the standard pattern edges: 01,12,23,34,45,50,03,14 (indices of triples).
PAT={(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,3),(1,4)}
def ok(sel):
    Ts=[t for t,_ in sel]; Ls=[l for _,l in sel]
    # pairwise intersections
    for i in range(6):
        for j in range(i+1,6):
            inter=Ts[i]&Ts[j]
            want = (i,j) in PAT or (j,i) in PAT
            if want:
                if len(inter)!=1: return False
            else:
                if len(inter)!=0: return False
    # line multiplicities for t=4: at most 2 triples per line
    from collections import Counter
    c=Counter(Ls)
    if max(c.values())>2: return False
    return True
found=False
for sel in itertools.combinations(triples,6):
    if ok(sel):
        found=True
        print("FOUND", [tuple(sorted(T)) for T,_ in sel], [l for _,l in sel])
        break
print("F-free:", not found)
