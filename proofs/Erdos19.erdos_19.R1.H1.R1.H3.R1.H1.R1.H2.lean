import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1
-- Credit: @Rekkonnect
--
-- H2 is the LOWER residual band: 14 <= n, no block within 6 of n,
-- |b| < (5(n-|b|)-10)/2 for every block, 3 <= |L_{>=3}|, n <= 2|b| for some block b,
-- every half-sized block is met by an outside >=3-block, and 5|b|+5 < 3n for every b.
--
-- Checkpoint: the hypotheses are instantiated and the band arithmetic is reduced to the
-- two key numeric constraints. The colouring construction itself is still open (sorry).

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin hLUbig hdegBig hhitB hbig hlower
  -- The witness block: n <= 2|b| and 5|b|+5 < 3n, hence n/2 <= |b| < (3n-5)/5.
  obtain ⟨b, hb, h2b⟩ := hbig
  have h5b : 5 * b.card + 5 < 3 * n := hlower b hb
  have hband_lo : n / 2 ≤ b.card := by omega
  have hband_hi : b.card < (3 * n - 5) / 5 := by omega
  -- No block is within 6 of n, so |b| <= n - 7; combined with the lower band this
  -- forces n to be large enough that the outside set U = univ \ b is nonempty.
  have hnotNear : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
  have hu7 : 7 ≤ n - b.card := by omega
  have hb_lt : b.card < (5 * (n - b.card) - 10) / 2 := hnoLin b hb
  -- Every half-sized block is met by an outside >=3-block (hhitB), so the outside
  -- family L_U(b) is nonempty and contains a line hitting b.
  obtain ⟨a, haLU, hab⟩ := hhitB b hb h2b
  -- The goal is a proper n-colouring of L. The construction is the open part.
  sorry
