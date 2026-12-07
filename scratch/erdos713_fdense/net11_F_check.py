import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from classify_nets import net
from classify_designs import Incidence, find_hexagon, line_multiplicity_ok
pts, lines = net(11, [0,1], vertical=False)
v=len(pts)
inc=Incidence(pts, lines)
st=time.time()
res=find_hexagon(inc, limit=1, max_per_line=2)
print("v",v,"b",len(lines),"time",time.time()-st)
if res:
    Ts,Ls=res[0]; print("FOUND", line_multiplicity_ok(Ts,Ls,4)[0], [sorted(T) for T in Ts])
else:
    print("NONE")
