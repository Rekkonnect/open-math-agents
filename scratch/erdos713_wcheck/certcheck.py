import json, hashlib, itertools, sys
sys.path.insert(0, r"scratch\erdos713_check")
from pq_4lemma_lib import one_param, passing_roles, N
cert=json.load(open(r"scratch\erdos713_check\q27_4lemma_certificate.json"))
print("keys", {k:(len(v) if isinstance(v,list) else v) for k,v in cert.items() if k!='orbit_hash'})
fails=[tuple(x) for x in cert["failures"]]
sols=[tuple(x[0]) for x in cert["solutions"]]
unres=[tuple(x) for x in cert["unresolved_list"]]
print("counts", len(fails), len(sols), len(unres), "partition ok", set(fails)==set(sols)|set(unres), len(set(sols)&set(unres)))
# recompute orbit hash
h=hashlib.sha256(); cnt=0
for comb in itertools.combinations(range(1,N),3):
    T=(0,)+comb; cnt+=1; h.update(bytes(str(T),'ascii'))
print("orbits",cnt,"hash ok",h.hexdigest()==cert["orbit_hash"])
# sample 2000 random orbits: one_param should succeed unless in fail list
import random
random.seed(1); bad=0; tested=0
for _ in range(2000):
    T=(0,)+tuple(sorted(random.sample(range(1,N),3)))
    if T in set(fails): continue
    tested+=1
    if one_param(list(T)) is None: bad+=1; print("UNEXPECTED FAIL",T)
print("sample tested",tested,"unexpected fails",bad)
# verify the 64 failures: role search solves exactly 40, unresolved 24
r_ok=0; r_bad=[]
for T in fails:
    r=passing_roles(list(T))
    if r: r_ok+=1
    else: r_bad.append(T)
print("role search solved",r_ok,"unresolved",len(r_bad),"matches cert", r_ok==len(sols) and set(r_bad)==set(unres))
