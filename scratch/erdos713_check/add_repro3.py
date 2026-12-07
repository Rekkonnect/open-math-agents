p=r"scratch\erdos713_check\RESEARCH_LOG.md"
s=open(p,encoding="utf-8").read()
old="python scratch\\erdos713_check\\book_ring22.py    # M=22 ring: F-free; monotonicity threshold"
new=old+"\npython scratch\\erdos713_check\\pq_pq_book_ring.py # Q=9 P_Q-P_Q-book ring: F-free\npython scratch\\erdos713_check\\pq_pq_book_ring27.py # Q=27 ring: inconclusive (long)"
if old in s:
    s=s.replace(old,new,1); open(p,"w",encoding="utf-8",newline="\n").write(s); print("updated")
else:
    print("not found")
