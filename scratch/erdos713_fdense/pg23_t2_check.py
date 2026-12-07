import sys
sys.path.insert(0, r"scratch\erdos713_check")
from classify_designs import pg2, Incidence, find_hexagon, line_multiplicity_ok
pts, lines = pg2(3)
inc = Incidence(pts, lines)
for t in (2,4):
    res = find_hexagon(inc, limit=1, max_per_line=t//2)
    print("PG(2,3) t",t,"F",bool(res))
    if res:
        print("  mult ok", line_multiplicity_ok(res[0][0],res[0][1],t)[0])
