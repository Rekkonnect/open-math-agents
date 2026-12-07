import sys, time
sys.path.insert(0, r"scratch\erdos713_check")
from charging import exhaustive
st=time.time(); exhaustive(7); print("elapsed",time.time()-st)
