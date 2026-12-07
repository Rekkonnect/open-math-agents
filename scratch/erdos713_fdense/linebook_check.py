import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok
# one line on 10 points, t=12
v=10; lines=[tuple(range(10))]
inc=Incidence(list(range(v)), lines)
for t in (4, 10, 11, 12):
    st=time.time()
    res=find_hexagon(inc, limit=1, max_per_line=t//2)
    print("t",t,"F",bool(res),"time",round(time.time()-st,3))
    if res:
        Ts,Ls=res[0]; print("  mult", line_multiplicity_ok(Ts,Ls,t)[0], [sorted(T) for T in Ts])
