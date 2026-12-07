import sys
sys.path.insert(0, r"scratch\erdos713_check")
sys.path.insert(0, r"scratch\erdos713_wcheck")
from hexagon_counterexamples import stats
from classify_designs import pg2, ag2, doily_gq22, gq24_from_schlafli
pts,lines=pg2(3); stats(len(pts),lines,"PG(2,3)")
pts,lines=ag2(4); stats(len(pts),lines,"AG(2,4)")
pts,lines=ag2(5); stats(len(pts),lines,"AG(2,5)")
pts,lines=pg2(3); keep=[p for p in pts if p!=0]; idx={p:i for i,p in enumerate(keep)}
tl=[]
for L in lines:
    L2=[idx[p] for p in L if p!=0]
    if len(L2)>=2: tl.append(tuple(sorted(L2)))
stats(len(keep),tl,"truncated PG(2,3)")
pts,lines=doily_gq22(); stats(len(pts),lines,"GQ(2,2)")
pts,lines=gq24_from_schlafli(r"scratch\erdos713_check\schlafli_gq24.py"); stats(len(pts),lines,"GQ(2,4)")
