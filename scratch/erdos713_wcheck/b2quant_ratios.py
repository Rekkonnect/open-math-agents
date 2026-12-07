"""Checker: constants and ratios for W-ext / B2-quant on the known families."""
import math

def report(name, n, e, W):
    gap=math.sqrt(3)/2 - e/n**1.5
    ratio=W/(gap*gap*n*n) if gap>0 else float('inf')
    print(f"{name:38s} n={n:12.1f} e={e:14.1f} coeff={e/n**1.5:.6f} gap={gap:.6f} W/n^2={W/n**2:.6f} ratio={ratio:.4f}")

print("=== books / rings / joins ===")
for M in (12,20,50,77,78,100,500,2000):
    n=M+9; e=9*M; W=9*M*(M-1)//2 + 36*(M-2)
    report(f"K_9,{M}", n,e,W)
for M in (12,20,50,100,500):
    n=M+9; e=36+9*M; W=9*M*(M-1)//2 + 36*(M+7)
    report(f"K9 join I_{M}", n,e,W)
for M in (22,50,100,500):
    n=3*M+24; e=27*M; W=3*9*M*(M-1)//2
    # ring: three K_{9,M}; W ~ 3*9*C(M,2) + lower order
    W=3*9*M*(M-1)//2
    report(f"R_3({M})", n,e,W)

print("\n=== bridge P_Q + K_9,M, M=alpha N, N=Q^2/3 ===")
for Q in (27,81,243,729):
    N=Q*Q/3; ePQ=Q*(Q*Q-3)/6
    for alpha in (0.01,0.1,0.2,1.0):
        M=alpha*N; n=N+M+9; e=ePQ+9*M+1; W=9*M*(M-1)/2
        report(f"bridge Q={Q} alpha={alpha}", n,e,W)

print("\n=== line book: P_Q + t outside on a collinear triple ===")
for Q in (27,81,243):
    N=Q*Q/3; ePQ=Q*(Q*Q-3)/6
    for alpha in (0.01,0.1,1.0):
        t=alpha*N; n=N+t; e=ePQ+3*t; W=3*t*(t-1)/2
        report(f"linebook Q={Q} alpha={alpha}", n,e,W)

print("\n=== near-pencil / PG / nets (t=4 incidence graphs) ===")
for v in (15,30,100,1000):
    n=5*v; e=4*(3*v-3); W=4*((v-1)*(v-2)//2)+6*(v-1)
    report(f"near-pencil v={v}", n,e,W)
for q in (3,5,7,13,31):
    v=q*q+q+1; n=5*v; e=4*v*(q+1); W=4*v*(q+1)*q//2 + 6*v*(q+1)
    report(f"PG(2,{q}) t=4", n,e,W)
for q in (5,7,11,31):
    v=q*q; b=q*q; e1=v*(q+1); n=v+4*b; e=4*e1; W=4*v*(q+1)*q//2 + 6*v*(q+1)
    report(f"AG(2,{q}) t=4", n,e,W)

print("\n=== split Cayley hexagon H(q), t=4 (F-free for 4<=t<=9) ===")
for q in (3,5,7,9,16,25):
    v=(q**6-1)//(q-1); b=v; e1=v*(q+1); n=v+4*b; e=4*e1
    W=4*v*(q+1)*q//2 + 6*v*(q+1)
    report(f"H({q}) t=4", n,e,W)

print("\n=== linear-space closure of H(q): add all 2-point lines ===")
for q in (3,5,7):
    v=(q**6-1)//(q-1); pairs=v*(v-1)//2; pl=v*(q+1)*q//2
    b2=pairs-pl; b=v+b2; e1=v*(q+1); I=e1+2*b2; n=v+4*b; e=4*I
    W=4*v*(q+1)*q//2 + 6*v*(q+1)
    report(f"closure H({q})", n,e,W)

print("\n=== disjoint 4-lines closure ===")
for v,k in ((20,5),(100,25),(1000,250)):
    b=v*(v-1)//2 - 5*k; I=v*(v-1)-8*k; n=v+4*b; e=4*I
    W=4*6*k + 6*4*k
    report(f"disjoint-4 v={v}", n,e,W)
