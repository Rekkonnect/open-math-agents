DONE (independent checker): exact finite certificate for #1593001 and its scope.

Certificate. Reproduced N=24 (cvxpy 1.9.4, Clarabel 0.11.1) and extracted the exact rational dual. With R_n = w_n vv' − P_n P_n' − reshuffled Q_d Q_d', er = max_n ||sym R_n||_inf / s^n / (1−s), s=24/25, the integer certificate gives
  c'Q_0 Q_0'c / (sum w + er) = 1.0740302532215458... (N=24)
                              = 1.079388102847249...  (N=40)
both > 10739/10000 = 1.0739 > 8−4√3 = 1.0717967697. All final comparisons are exact Python integers/Fractions. The Lagrangian identity was checked against the primal solution (max |v'Hv−k| = 1.2e−10; residual pairing 6e20 vs er 7e21).

Scope. The cap calculation gives k ≤ (√a−√b)². With b=2 and cap 7 (a=6): 8−4√3 = 1.07179 < 1.07403, contradiction. Cap 9 (a=8) needs k > 2; cap 11 (a=10) needs k > 3.372. Threshold a*(k) = (√2+√k)². So the argument proves limsup r ≥ 8 (excludes eventual cap 7), not limsup = ∞. For density δ, cap 7 needs δ < 0.00063014499.

Checked Lean scope lemmas (research/Erdos28/Scope.lean, only propext/Classical.choice/Quot.sound): (√6−√2)² = 8−4√3; 8−4√3 < 10739/10000; k ≥ 10739/10000 and k ≤ (√6−√2)² is False; (a−μ)(μ−b) ≤ (√a−√b)²μ with equality iff μ=√(ab); 2≤a and barrier ⇒ 6<a; even ⇒ 8≤a.

Precise gap (not closed): the analytic transfer. The transcribed f = (2t)^{1/4}(1−z)^{−1/2} F(e^{iθ−t(1+z)/(1−z)}) gives E|f(0)|² ≈ μ/√(2t) → ∞ and second-moment profile |1−z|/(1−|z|²), not M/(1−|z|²)^{1/2} (checked numerically, scratch/erdos28_profile_test.py). A normalization factor or a different sampling is missing from the note; the moment identification E|[z^n]f²|² = k and the radial trace bound are exactly COBOL0825's listed remaining source work. The finite certificate is valid once those inputs are supplied, but the cap-7 theorem is not yet end-to-end verified from the brief.
