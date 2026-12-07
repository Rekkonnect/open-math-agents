import sys, itertools, time, json, hashlib
sys.path.insert(0, r"scratch\erdos713_check")
from pq_4lemma_lib import one_param, passing_roles, N
rest=list(range(1,N)); fail=[]; cnt=0; t0=time.time(); h=hashlib.sha256()
for comb in itertools.combinations(rest,3):
    T=(0,)+comb; cnt+=1; h.update(bytes(str(T),'ascii'))
    if one_param(list(T)) is None:
        fail.append(T); print("FAIL",T, flush=True)
    if cnt%200000==0:
        print("checked",cnt,"fail",len(fail),"time",round(time.time()-t0,1), flush=True)
print("ONE_PARAM_DONE",cnt,"fail",len(fail),"time",round(time.time()-t0,1), flush=True)
solutions=[]; unresolved=[]
for T in fail:
    r=passing_roles(list(T))
    if r: solutions.append((T,r))
    else:
        unresolved.append(T); print("UNRESOLVED",T, flush=True)
summary={"orbits":cnt,"one_param_fail":len(fail),"role_search_solved":len(solutions),
         "unresolved":len(unresolved),"failures":[list(t) for t in fail],
         "solutions":[[list(t),list(r)] for t,r in solutions],
         "unresolved_list":[list(t) for t in unresolved],
         "orbit_hash":h.hexdigest(),"time_s":round(time.time()-t0,1)}
open(r"scratch\erdos713_check\q27_4lemma_certificate.json","w").write(json.dumps(summary,indent=1))
print("SUMMARY",json.dumps({k:v for k,v in summary.items() if k not in ('failures','solutions','unresolved_list')}), flush=True)
