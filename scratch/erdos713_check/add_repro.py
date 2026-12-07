import re
p=r"scratch\erdos713_check\RESEARCH_LOG.md"
s=open(p,encoding="utf-8").read()
old="python scratch\\erdos713_check\\pq_k24_27.py     # Q=27 K_{2,4} 2-sums: contain F"
new=old+"\npython scratch\\erdos713_check\\book_chain.py    # two/three K_{9,12} books 2-summed: contain F\npython scratch\\erdos713_check\\book_ring.py     # three/four book ring: 2-connected, F-free"
if old in s:
    s=s.replace(old,new,1)
    open(p,"w",encoding="utf-8",newline="\n").write(s)
    print("updated")
else:
    print("old not found")
