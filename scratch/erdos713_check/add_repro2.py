p=r"scratch\erdos713_check\RESEARCH_LOG.md"
s=open(p,encoding="utf-8").read()
old="python scratch\\erdos713_check\\book_ring_m.py   # M=12,14,20 rings: F-free"
if old not in s:
    old="python scratch\\erdos713_check\\book_ring.py     # three/four book ring: 2-connected, F-free"
    new=old+"\npython scratch\\erdos713_check\\book_ring_m.py   # M=12,14,20 rings: F-free\npython scratch\\erdos713_check\\book_ring22.py    # M=22 ring: F-free; monotonicity threshold"
else:
    new=old+"\npython scratch\\erdos713_check\\book_ring22.py    # M=22 ring: F-free; monotonicity threshold"
if old in s:
    s=s.replace(old,new,1); open(p,"w",encoding="utf-8",newline="\n").write(s); print("updated")
else:
    print("not found")
