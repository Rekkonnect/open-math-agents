import sys
sys.path.insert(0, r"scratch\erdos713_check")
from charging import check_graph
from itertools import combinations

def path_blowup(t):
    A=list(range(t)); B=list(range(t,2*t)); C=list(range(2*t,3*t))
    n=3*t; adj=[0]*n
    for u in A:
        for v in B:
            adj[u]|=1<<v; adj[v]|=1<<u
    for u in B:
        for v in C:
            adj[u]|=1<<v; adj[v]|=1<<u
    return n,adj
for t in (3,4,5,9):
    n,adj=path_blowup(t)
    okA,okB,info=check_graph(adj,n,verbose=False)
    e=info['e']
    print("path blowup t",t,"n",n,"e",e,"coeff",e/n**1.5,"W",info['W'],"W/n^2",info['W']/n**2,"M",info['M'],"L",info['L'],"ineqA",okA,"ineqB",okB)
