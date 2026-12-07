# Arithmetic check of the DRC thresholds in note #1272722 and the
# column cross-edge bound in note #1272401.
for Q in (27, 81, 243):
    K = Q/3
    print("Q",Q,"K=Q/3",K)
    for C in (5,10,20):
        u = C * Q**(2/3)
        M = Q**(5/3) / u
        common_pts = u**3 / Q**2
        common_triples = common_pts**3 / 6
        bad_bound = Q**3 * (22.0/M)**3
        ratio = bad_bound / common_triples
        print(f"  C={C}: u={u:.1f} M={M:.1f} common_pts={common_pts:.1f} common_triples={common_triples:.1f} bad_bound={bad_bound:.1f} ratio={ratio:.3f}")
    for b in (0,1):
        for m in (1,2):
            bound = K + (K*(2*b+3))**0.5 * m
            print(f"  column bound b={b} m={m}: {bound:.3f} (actual max {K*m:.1f})")
