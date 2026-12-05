import FormalConjectures.ErdosProblems.«712»

open Finset
open scoped Classical

namespace Test

variable {α : Type*} [DecidableEq α]

lemma card_three_of_ne {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 := by
  simp [hxy, hxz, hyz]

lemma three_subset_of_four {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {t : Finset α} (htsub : t ⊆ ({a, b, c, d} : Finset α)) (htcard : t.card = 3) :
    t = {a, b, c} ∨ t = {a, b, d} ∨ t = {a, c, d} ∨ t = {b, c, d} := by
  have ht_sub : ∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx
    have h := htsub hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hmiss : a ∉ t ∨ b ∉ t ∨ c ∉ t ∨ d ∉ t := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    have hsub : ({a, b, c, d} : Finset α) ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({a, b, c, d} : Finset α).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    have hle := Finset.card_le_card hsub
    omega
  rcases hmiss with ha | hb | hc | hd
  · right; right; right
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · exact absurd hx ha
      · simp
      · simp
      · simp
    · rw [htcard]
      exact (card_three_of_ne hbc hbd hcd).le
  · right; right; left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · exact absurd hx hb
      · simp
      · simp
    · rw [htcard]
      exact (card_three_of_ne hac had hcd).le
  · right; left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hx hc
      · simp
    · rw [htcard]
      exact (card_three_of_ne hab had hbd).le
  · left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd hx hd
    · rw [htcard]
      exact (card_three_of_ne hab hac hbc).le

end Test

namespace Test2

variable {n : ℕ}

noncomputable def edgeA (H : Finset (Finset (Fin n))) (i j k : Fin n) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset (Fin n)) ∈ H then 1 else 0

lemma edgeA_01 (H) (i j k : Fin n) : edgeA H i j k = 0 ∨ edgeA H i j k = 1 := by
  unfold edgeA
  split_ifs <;> simp

lemma edgeA_zero_of_eq (H) {i j k : Fin n} (h : i = j ∨ i = k ∨ j = k) : edgeA H i j k = 0 := by
  unfold edgeA
  rw [if_neg]
  rintro ⟨hij, hik, hjk, -⟩
  rcases h with rfl | rfl | rfl
  · exact hij rfl
  · exact hik rfl
  · exact hjk rfl

lemma edgeA_symm12 (H) (i j k : Fin n) : edgeA H i j k = edgeA H j i k := by
  have hset : ({i, j, k} : Finset (Fin n)) = {j, i, k} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_symm13 (H) (i j k : Fin n) : edgeA H i j k = edgeA H k j i := by
  have hset : ({i, j, k} : Finset (Fin n)) = {k, j, i} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_symm23 (H) (i j k : Fin n) : edgeA H i j k = edgeA H i k j := by
  have hset : ({i, j, k} : Finset (Fin n)) = {i, k, j} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_eq_one_iff (H) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edgeA H i j k = 1 ↔ ({i, j, k} : Finset (Fin n)) ∈ H := by
  unfold edgeA
  by_cases hmem : ({i, j, k} : Finset (Fin n)) ∈ H
  · rw [if_pos ⟨hij, hik, hjk, hmem⟩]
    exact ⟨fun _ => hmem, fun _ => rfl⟩
  · rw [if_neg (by rintro ⟨-, -, -, h⟩; exact hmem h)]
    exact ⟨fun h => by norm_num at h, fun h => absurd h hmem⟩

/-- The uniform weights sum to one. -/
lemma sum_unif_inv (hn : 0 < n) : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The edge indicator of a K_4^3-free 3-graph satisfies the local tetrahedron
condition. -/
lemma edgeA_tet (H : Finset (Finset (Fin n)))
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hijk : edgeA H i j k = 1) :
    edgeA H i j l + edgeA H i k l + edgeA H j k l ≤ 2 := by
  have h0 : ({i, j, k} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hij hik hjk).mp hijk
  by_contra hle
  push Not at hle
  rcases edgeA_01 H i j l with h1 | h1 <;>
    rcases edgeA_01 H i k l with h2 | h2 <;>
    rcases edgeA_01 H j k l with h3 | h3
  all_goals try { rw [h1, h2, h3] at hle; norm_num at hle }
  have hm1 : ({i, j, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hij hil hjl).mp h1
  have hm2 : ({i, k, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hik hil hkl).mp h2
  have hm3 : ({j, k, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hjk hjl hkl).mp h3
  have hsub : ({i, j, k, l} : Finset (Fin n)).powersetCard 3 ⊆ H := by
    intro t ht
    obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
    rcases Test.three_subset_of_four hij hik hil hjk hjl hkl htsub htcard with
      rfl | rfl | rfl | rfl
    · exact h0
    · exact hm1
    · exact hm2
    · exact hm3
  exact hfree ⟨{i, j, k, l}, by simp [hij, hik, hil, hjk, hjl, hkl], hsub⟩

end Test2
