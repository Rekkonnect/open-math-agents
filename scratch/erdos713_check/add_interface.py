p=r"scratch\erdos713_check\RESEARCH_LOG.md"
s=open(p,encoding="utf-8").read()
old="| Remaining gap | (Interface): `W` of pairs not both in `P_Q` is `o(n²)+O(W_H)+O(mQ)`; induction on `H` + #1272401/#1272722 |"
new="| Remaining gap | (Interface): `W_noncore <= W_H + (1+o(1))mQ² + o(n²)`; `m=o(Q²)`, `W_H=o(m²)`; common-outside-neighbour part + uniform induction to verify |"
if old in s:
    s=s.replace(old,new,1); open(p,"w",encoding="utf-8",newline="\n").write(s); print("updated")
else:
    print("not found")
