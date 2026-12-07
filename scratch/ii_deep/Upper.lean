import Theta33Copy
import Count
import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1

/-! Upper bound `ex(n, θ(3,3)) = O(n^{4/3})`. -/

open SimpleGraph Finset
open scoped Classical

namespace Theta33

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The degree of a vertex in an induced subgraph on a finset. -/
theorem degree_induce_finset (G : SimpleGraph W) [DecidableRel G.Adj]
    (s : Finset W) (v : s) :
    (G.induce (s : Set W)).degree v = (G.neighborFinset v.val ∩ s).card := by
  have himg : ((G.induce (s : Set W)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (s : Set W))) = G.neighborFinset v.val ∩ s := by
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ (s : Set W))), himg]

/-- The upper bound: `ex(n, θ(3,3))^3 ≤ 8000 n^4`. -/
theorem theta33_upper_cubic (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n theta33) ^ 3 ≤ 8000 * n ^ 4 := by
  classical
  have nb : theta33 ≠ ⊥ := by
    intro h
    have hadj : theta33.Adj (Sum.inl 0) (Sum.inr (0, 0)) := by decide
    rw [h] at hadj
    exact hadj
  obtain ⟨X, _, ext⟩ := exists_isExtremal_free (V := Fin n) nb
  obtain ⟨hfree, hcard⟩ := isExtremal_free_iff.mp ext
  rw [Fintype.card_fin] at hcard
  obtain ⟨S, H, hHX, hbip, hhalf⟩ := E713BondySimonovits.exists_bipartite_sub X
  have hHfree : theta33.Free H := fun ⟨e⟩ =>
    hfree ⟨⟨⟨e, fun {u v} h => hHX (e.toHom.map_rel' h)⟩, e.injective⟩⟩
  have hHalf : extremalNumber n theta33 ≤ 2 * H.edgeFinset.card := by
    rw [← hcard]
    convert hhalf using 1
    congr 1
    ext e
    simp
  by_cases hsmall : H.edgeFinset.card ≤ 10 * n
  · have he : extremalNumber n theta33 ≤ 20 * n := by omega
    calc (extremalNumber n theta33) ^ 3 ≤ (20 * n) ^ 3 := Nat.pow_le_pow_left he 3
      _ = 8000 * n ^ 3 := by ring
      _ ≤ 8000 * n ^ 4 := by
          apply Nat.mul_le_mul_left
          calc n ^ 3 = n ^ 3 * 1 := by ring
            _ ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn
            _ = n ^ 4 := by ring
  · push Not at hsmall
    let d := (H.edgeFinset.card - 1) / n
    have hd10 : 10 ≤ d := by
      dsimp [d]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : d * Fintype.card (Fin n) < H.edgeFinset.card := by
      rw [Fintype.card_fin]
      have hdiv : d * n ≤ H.edgeFinset.card - 1 := Nat.div_mul_le_self _ _
      omega
    obtain ⟨U, hne, hmin⟩ := E713BondySimonovits.exists_min_deg_sub H d hlt
    have hUne : Nonempty U := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨⟨x, hx⟩⟩
    let Z : SimpleGraph U := H.induce (U : Set (Fin n))
    have hZmin : ∀ v : U, d + 1 ≤ Z.degree v := by
      intro v
      have hv := hmin v.val v.property
      change d + 1 ≤ (H.induce (U : Set (Fin n))).degree v
      rw [degree_induce_finset]
      have hcardU : (H.neighborFinset v.val ∩ U).card = (U.filter (H.Adj v.val)).card := by
        congr 1
        ext x
        simp [and_comm]
      rw [hcardU]
      exact hv
    have hZbip : Z.IsBipartite := by
      let c : U → Fin 2 := fun x => if x.val ∈ S then 0 else 1
      refine ⟨⟨c, ?_⟩⟩
      intro u v huv
      have hAdj : H.Adj u.val v.val := huv
      have hiff := hbip u.val v.val hAdj
      by_cases hu : u.val ∈ S <;> by_cases hv : v.val ∈ S
      · simp [c, hu, hv] at hiff
      · simp [c, hu, hv]
      · simp [c, hu, hv]
      · simp [c, hu, hv] at hiff
    have hZfree : theta33.Free Z := fun ⟨e⟩ =>
      hHfree ⟨(SimpleGraph.Copy.induce H (U : Set (Fin n))).comp e⟩
    obtain ⟨r⟩ := hUne
    have hcount := main_count (X := Z) (d := d + 1) hZmin hZfree hZbip r
    have hUle : Fintype.card U ≤ n := by
      have := Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ (U : Set (Fin n))))
      simpa using this
    have hcount' : (d + 1) * (d + 1 - 3) * (d + 1 - 9) ≤ 12 * n := by
      have : 12 * Fintype.card U ≤ 12 * n := Nat.mul_le_mul_left 12 hUle
      omega
    have hD10 : 10 ≤ d + 1 := by omega
    have hcube : (d + 1) ^ 3 ≤ 240 * n := by
      have hkey : (d + 1) ^ 3 ≤ 20 * ((d + 1) * (d + 1 - 3) * (d + 1 - 9)) := by
        have h3 : ((d + 1 - 3 : ℕ) : ℤ) = (d + 1 : ℤ) - 3 := by omega
        have h9 : ((d + 1 - 9 : ℕ) : ℤ) = (d + 1 : ℤ) - 9 := by omega
        have hQ : 0 ≤ 19 * ((d + 1 : ℤ) - 10) ^ 2 + 140 * ((d + 1 : ℤ) - 10) + 40 := by
          nlinarith [sq_nonneg ((d + 1 : ℤ) - 10)]
        have hz : ((d + 1 : ℤ)) ^ 3 ≤
            20 * ((d + 1 : ℤ) * ((d + 1 : ℤ) - 3) * ((d + 1 : ℤ) - 9)) := by
          nlinarith [hQ]
        have hz' : ((d + 1 : ℕ) : ℤ) ^ 3 ≤
            20 * (((d + 1 : ℕ) : ℤ) * (((d + 1 - 3 : ℕ) : ℤ)) *
              (((d + 1 - 9 : ℕ) : ℤ))) := by
          rw [h3, h9]
          exact hz
        exact_mod_cast hz'
      calc (d + 1) ^ 3 ≤ 20 * ((d + 1) * (d + 1 - 3) * (d + 1 - 9)) := hkey
        _ ≤ 20 * (12 * n) := Nat.mul_le_mul_left 20 hcount'
        _ = 240 * n := by ring
    have hHle : H.edgeFinset.card ≤ (d + 1) * n := by
      have h1 : H.edgeFinset.card - 1 < (d + 1) * n := by
        dsimp [d]
        have := Nat.lt_mul_div_succ (H.edgeFinset.card - 1) (by omega : 0 < n)
        linarith
      omega
    have he_le : extremalNumber n theta33 ≤ 2 * (d + 1) * n := by
      have : 2 * ((d + 1) * n) = 2 * (d + 1) * n := by ring
      omega
    calc (extremalNumber n theta33) ^ 3 ≤ (2 * (d + 1) * n) ^ 3 :=
          Nat.pow_le_pow_left he_le 3
      _ = 8 * (d + 1) ^ 3 * n ^ 3 := by ring
      _ ≤ 8 * (240 * n) * n ^ 3 := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          exact hcube
      _ = 1920 * n ^ 4 := by ring
      _ ≤ 8000 * n ^ 4 := by
          apply Nat.mul_le_mul_right
          norm_num

end

end Theta33
