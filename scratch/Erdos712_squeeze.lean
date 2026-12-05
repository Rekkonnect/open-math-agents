import FormalConjectures.ErdosProblems.«712»

/-!
# Erdős 712: a limit-extraction reduction

The root statement asks for the limit of
`Hypergraph.cliqueExtremalNumber n r k / n.choose r`.
This file records the elementary reduction: two-sided asymptotic bounds with the
same candidate function pin the limit.  The open content of Erdős 712 is exactly
the pair of bounds; the extraction is proved here.
-/

open Filter
open scoped Topology

namespace OMA.Erdos712

/-- If the normalized extremal numbers are eventually squeezed between
`(c k r - ε) * C(n,r)` and `(c k r + ε) * C(n,r)` for every `ε > 0`, then the
normalized extremal numbers tend to `c k r`. -/
theorem tendsto_ratio_of_bounds (c : ℕ → ℕ → ℝ)
    (hlower : ∀ k r : ℕ, 2 < r → r < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (c k r - ε) * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ))
    (hupper : ∀ k r : ℕ, 2 < r → r < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ (c k r + ε) * (n.choose r : ℝ)) :
    ∀ k r : ℕ, 2 < r → r < k →
      Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ))
        atTop (𝓝 (c k r)) := by
  intro k r hr hk
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop,
      dist ((Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ))
        (c k r) < ε := by
    have hδ : 0 < ε / 2 := by linarith
    filter_upwards [hlower k r hr hk (ε / 2) hδ, hupper k r hr hk (ε / 2) hδ,
      eventually_ge_atTop r] with n hl hu hn
    have hC : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have h1 : c k r - ε / 2 ≤
        (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) := by
      rw [le_div_iff₀ hC]
      linarith
    have h2 : (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) ≤
        c k r + ε / 2 := by
      rw [div_le_iff₀ hC]
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.1 hev

/-- Erdős 712 follows from a candidate answer function and the two matching
bounds.  The hypothesis `hans` only names the candidate; the mathematical
content is `hlower` and `hupper`. -/
theorem erdos_712_of_bounds (c : ℕ → ℕ → ℝ)
    (hans : Erdos712.erdos_712.answer = c)
    (hlower : ∀ k r : ℕ, 2 < r → r < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (c k r - ε) * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ))
    (hupper : ∀ k r : ℕ, 2 < r → r < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ (c k r + ε) * (n.choose r : ℝ)) :
    type_of% @Erdos712.erdos_712 := by
  intro k r hr hk
  rw [hans]
  exact tendsto_ratio_of_bounds c hlower hupper k r hr hk

/-- A one-instance form: for fixed `(k, r)`, matching two-sided bounds give the
limit at that instance. -/
theorem tendsto_ratio_instance {k r : ℕ} (c : ℝ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (c - ε) * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ))
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ (c + ε) * (n.choose r : ℝ)) :
    Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ))
      atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      dist ((Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ)) c < ε := by
    filter_upwards [hlower (ε / 2) hδ, hupper (ε / 2) hδ, eventually_ge_atTop r]
      with n hl hu hn
    have hC : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have h1 : c - ε / 2 ≤
        (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) := by
      rw [le_div_iff₀ hC]
      linarith
    have h2 : (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) ≤
        c + ε / 2 := by
      rw [div_le_iff₀ hC]
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.1 hev

end OMA.Erdos712
