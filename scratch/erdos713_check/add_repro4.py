p=r"scratch\erdos713_check\RESEARCH_LOG.md"
s=open(p,encoding="utf-8").read()
old="python scratch\\erdos713_check\\pq_pq_book_ring27.py # Q=27 ring: inconclusive (long)"
new=old+"\npython scratch\\erdos713_check\\pq_spread_book.py    # Q=27 spread 4-sets: F\npython scratch\\erdos713_check\\pq_spread_line.py    # line+point 4-set: F\npython scratch\\erdos713_check\\pq_spread_more.py    # remaining column types: F\npython scratch\\erdos713_check\\pq_spread_random.py  # 10 random 4-sets Q=27: F\npython scratch\\erdos713_check\\pq_spread_q81.py     # 5 random 4-sets Q=81: F"
if old in s:
    s=s.replace(old,new,1); open(p,"w",encoding="utf-8",newline="\n").write(s); print("updated")
else:
    print("not found")
