import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

/-!
# Step `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2` — the lower residual band

`H2` is the *lower* half of the large-block split of
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1`:

* `14 ≤ n`, every line has at least two points, two lines meet in at most one point,
  every pair of points lies on a line;
* `3 ≤ |L_{≥3}|` and no line has size within `6` of `n`;
* every line `b` satisfies `|b| < (5 * (n - |b|) - 10) / 2` (the all-`n` linear
  closure of the ancestor does *not* apply) and `5 * |b| + 5 < 3 * n`;
* some line has `n ≤ 2 * |b|`, and every such half-sized line is met by an outside
  line of size at least `3`.

## State of this checkpoint

The band arithmetic is instantiated and proved, the outside family `L_U(b)` is shown
to be a complete linear space on the outside points, and the exact colour deficit that
blocks the ancestor machinery is isolated and proved.  The colouring construction
itself is the open part and is left as `sorry` below.

## Two blockers found on the way

1. **Colour deficit (proved below).**  The ancestor's peeling colouring of `L_U(b)`
   uses `k = (5 * u - 10) / 2 + 1` colours (`u = n - |b|`), while the extension
   theorem `color_of_small_outside_plus1` needs `k ≤ |b| + 1`.  The band hypothesis
   is exactly the strict opposite, `|b| < (5 * u - 10) / 2`, so the deficit is at
   least one colour and no ancestor closure theorem applies (each is blocked by a
   specific hypothesis of `H2`).
2. **Private ancestors.**  `peeling_LU_coloring`, `color_of_small_outside_plus1`,
   `color_of_linear_outside` and `color_of_disjoint_LU` are `private` in
   `reductions/Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.lean`, so a separate proof file
   cannot call them; the Codex plan's steps 7 and 10 must be re-proved (or the
   reduction file must export them).
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n L hn14 hsize hlin hcov hcore hlarge3 hnoNear hnoLin hLUbig hdegBig hhitB hbig hlower
  obtain ⟨b, hb, h2b⟩ := hbig
  have h5b : 5 * b.card + 5 < 3 * n := hlower b hb
  -- No line is within 6 of n, so |b| ≤ n - 7.
  have hnotNear : ¬ n ≤ b.card + 6 := fun h => hnoNear ⟨b, hb, h⟩
  -- Outside set and its size.
  have hUcard : (Finset.univ \ b).card = n - b.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ, Fintype.card_fin]
  have hu_ge7 : 7 ≤ (Finset.univ \ b).card := by omega
  have hu_le_b : (Finset.univ \ b).card ≤ b.card := by omega
  -- The band hypothesis at the witness block.
  have hb_lt : b.card < (5 * (Finset.univ \ b).card - 10) / 2 := by
    rw [hUcard]
    exact hnoLin b hb
  -- Every half-sized line is met by an outside ≥ 3-line.
  obtain ⟨a, haLU, hab⟩ := hhitB b hb h2b
  have haLU_mem : a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card) := haLU
  have ha_mem_L : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU_mem).1).2
  have ha_ne_b : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU_mem).1).1
  have ha2 : 2 ≤ (a ∩ (Finset.univ \ b)).card := (Finset.mem_filter.mp haLU_mem).2
  -- The deficit: the ancestor extension theorem would need k ≤ |b| + 1 colours for
  -- L_U(b), but peeling gives (5u - 10)/2 + 1 and the band forbids (5u - 10)/2 ≤ |b|.
  have hdeficit : ¬ (5 * (Finset.univ \ b).card - 10) / 2 ≤ b.card := by
    rw [hUcard]
    have := hnoLin b hb
    omega
  -- The outside family is a complete linear space on the outside points.
  have hLU_complete : ∀ y : Fin n, ∀ y' : Fin n, y ∈ Finset.univ \ b → y' ∈ Finset.univ \ b → y ≠ y' →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
        y ∈ a ∧ y' ∈ a := by
    intro y y' hyU hyU' hyy'
    obtain ⟨e, heL, hye, hy'e⟩ := hcov y y' hyy'
    have hyb : y ∉ b := (Finset.mem_sdiff.mp hyU).2
    have hyb' : y' ∉ b := (Finset.mem_sdiff.mp hyU').2
    have heb : e ≠ b := fun h => hyb (h ▸ hye)
    have heL' : e ∈ L.erase b := Finset.mem_erase.mpr ⟨heb, heL⟩
    have he2 : 2 ≤ (e ∩ (Finset.univ \ b)).card := by
      have hsub : ({y, y'} : Finset (Fin n)) ⊆ e ∩ (Finset.univ \ b) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hye, hyU⟩
        · exact Finset.mem_inter.mpr ⟨hy'e, hyU'⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hyy'] at this
      exact this
    exact ⟨e, Finset.mem_filter.mpr ⟨heL', he2⟩, hye, hy'e⟩
  have hLU_lin : ∀ a a' : Finset (Fin n),
      a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card) →
      a' ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card) →
      a ≠ a' → (a ∩ a' ∩ (Finset.univ \ b)).card ≤ 1 := by
    intro a a' ha ha' hne
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha').1).2
    have h1 : (a ∩ a').card ≤ 1 := hlin a haL a' ha'L hne
    exact (Finset.card_le_card fun z hz => (Finset.mem_inter.mp hz).1).trans h1
  -- The band forces n ≥ 14 and |b| ≥ n/2, so n - |b| ≥ 7 (no line is within 6 of n)
  -- and the outside set U is nonempty.
  have hU_pos : (Finset.univ \ b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hcard0 : (Finset.univ \ b).card = 0 := by rw [h]; simp
    omega
  -- Remaining goal: a proper n-colouring of L.  Every closure theorem of the ancestors
  -- is blocked by a hypothesis of H2; the construction is the open part.
  sorry
