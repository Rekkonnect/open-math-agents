import FormalConjectures.ErdosProblems.«39»
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Erdős Problem 39 — verified compactness reduction.

The target asks for an infinite Sidon set whose counting function beats
`N ↦ N ^ (1/2 - ε)` for every `ε > 0`.  This file isolates the exact
finite-prefix input (`PrefixDomination`) and proves, with no `sorry`, that it
implies the target.  It also proves the converse, so the reduction is exact:
the target holds iff some unbounded envelope with the required Big-O growth
has finite-prefix domination.

The open mathematical input is `PrefixDomination f` for an envelope `f` such
as `f N = N ^ (1/2) / log (N + 2)`: no such finite-prefix family is known.
-/

open Filter Set
open scoped Topology

namespace Erdos39Deep

/-- The counting function of `A` up to `N`. -/
noncomputable def counting (A : Set ℕ) (N : ℕ) : ℕ := ((Set.Icc 1 N) ∩ A).ncard

/-- `S` is a finite Sidon set whose prefixes dominate `f` through the horizon `K`.

The condition is stated for the finset `S.filter (· ≤ N)` so that it only sees
`S ∩ {1, ..., K}`.  It is the finite-prefix condition R1.H1 of the earlier
worklogs, with the ambient finite set made explicit. -/
abbrev GoodPrefix (f : ℕ → ℝ) (K : ℕ) (S : Finset ℕ) : Prop :=
  IsSidon (S : Set ℕ) ∧ ∀ N ≤ K, f N ≤ ((S.filter fun n => n ≤ N).card : ℝ)

/-- For every horizon `K` there is one finite Sidon set that dominates `f` on
every prefix up to `K`.  This is the exact open counting input. -/
abbrev PrefixDomination (f : ℕ → ℝ) : Prop :=
  ∀ K, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ Set.Icc 1 K ∧ GoodPrefix f K S

/-- A `GoodPrefix` at horizon `K` restricts to a `GoodPrefix` at any smaller
horizon. -/
lemma GoodPrefix.mono {f : ℕ → ℝ} {K N : ℕ} {S : Finset ℕ}
    (h : GoodPrefix f K S) (hNK : N ≤ K) : GoodPrefix f N S :=
  ⟨h.1, fun M hM => h.2 M (le_trans hM hNK)⟩

/-- Filtering a good prefix at `N` is again a good prefix at `N` (the filter
only discards elements above the horizon, which do not occur in the prefixes
below `N`). -/
lemma GoodPrefix.filter_le {f : ℕ → ℝ} {K N : ℕ} {S : Finset ℕ}
    (h : GoodPrefix f K S) (hNK : N ≤ K) :
    GoodPrefix f N (S.filter fun n => n ≤ N) := by
  refine ⟨h.1.subset ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro M hM
    have hfilter : (S.filter (fun n => n ≤ N)).filter (fun n => n ≤ M)
        = S.filter (fun n => n ≤ M) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxS, _hxN⟩, hxM⟩
        exact ⟨hxS, hxM⟩
      · rintro ⟨hxS, hxM⟩
        exact ⟨⟨hxS, le_trans hxM hM⟩, hxM⟩
    rw [hfilter]
    exact h.2 M (le_trans hM hNK)

/-- The finite-prefix hypothesis gives an infinite Sidon set whose counting
function dominates `f` pointwise.  This is the compactness (ultrafilter) step.

The proof takes an ultrafilter extending `atTop`, reads off the stable value
`T N` of the finite prefix `S K ∩ {1, ..., N}`, and shows that the resulting
diagonal set has exactly those prefixes. -/
theorem exists_infinite_sidon_of_prefix_domination
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (h : PrefixDomination f) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ N, f N ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  classical
  -- Choose one good finite set for every horizon.
  let S : ℕ → Finset ℕ := fun K => Classical.choose (h K)
  have hS : ∀ K, (S K : Set ℕ) ⊆ Set.Icc 1 K ∧ GoodPrefix f K (S K) := fun K =>
    Classical.choose_spec (h K)
  -- An ultrafilter finer than `atTop`.
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- The diagonal set.
  let A : Set ℕ := {n | ∀ᶠ K in U, n ∈ (S K : Set ℕ)}
  -- For every `N`, the prefixes `S K ∩ {1, ..., N}` are eventually constant.
  have hex : ∀ N, ∃ T : Finset ℕ, (T : Set ℕ) ⊆ Set.Icc 1 N ∧
      ∀ᶠ K in U, (S K).filter (fun n => n ≤ N) = T := by
    intro N
    let g : Ultrafilter (Finset ℕ) :=
      U.map (fun K => (S K).filter (fun n => n ≤ N))
    let rangeN : Finset (Finset ℕ) := (Finset.Icc 1 N).powerset
    have hrange_mem : (rangeN : Set (Finset ℕ)) ∈ g := by
      rw [Ultrafilter.mem_map]
      filter_upwards [hU (Ici_mem_atTop N)] with K hK
      change (S K).filter (fun n => n ≤ N) ∈ (rangeN : Set (Finset ℕ))
      simp only [rangeN, Finset.mem_coe, Finset.mem_powerset]
      intro x hx
      simp only [Finset.mem_filter] at hx
      exact Finset.mem_Icc.mpr
        ⟨(Set.mem_Icc.mp ((hS K).1 hx.1)).1, hx.2⟩
    obtain ⟨T, hTmem, hTpure⟩ :=
      Ultrafilter.eq_pure_of_finite_mem rangeN.finite_toSet hrange_mem
    refine ⟨T, ?_, ?_⟩
    · intro x hx
      have hx' : T ⊆ Finset.Icc 1 N := by
        have hT : T ∈ (Finset.Icc 1 N).powerset := by
          have hT' : T ∈ (rangeN : Set (Finset ℕ)) := hTmem
          simpa only [rangeN, Finset.mem_coe] using hT'
        exact Finset.mem_powerset.mp hT
      exact Set.mem_Icc.mpr (Finset.mem_Icc.mp (hx' hx))
    · have hsingle : ({T} : Set (Finset ℕ)) ∈ g := by
        rw [hTpure, Ultrafilter.mem_pure]
        simp
      rw [Ultrafilter.mem_map] at hsingle
      filter_upwards [hsingle] with K hK
      simpa using hK
  let T : ℕ → Finset ℕ := fun N => Classical.choose (hex N)
  have hTsub : ∀ N, (T N : Set ℕ) ⊆ Set.Icc 1 N := fun N =>
    (Classical.choose_spec (hex N)).1
  have hTeq : ∀ N, ∀ᶠ K in U,
      (S K).filter (fun n => n ≤ N) = T N := fun N =>
    (Classical.choose_spec (hex N)).2
  -- The diagonal set has precisely the stable prefixes.
  have hAeq : ∀ N, A ∩ Set.Icc 1 N = (T N : Set ℕ) := by
    intro N
    ext n
    constructor
    · rintro ⟨hnA, hnN⟩
      have hmem : ∀ᶠ K in (U : Filter ℕ), n ∈ (T N : Set ℕ) := by
        filter_upwards [hnA, hTeq N] with K hK hEq
        rw [← hEq]
        exact Finset.mem_filter.mpr ⟨hK, (Set.mem_Icc.mp hnN).2⟩
      exact hmem.exists.choose_spec
    · intro hnT
      have hnN : n ∈ Set.Icc 1 N := hTsub N hnT
      refine ⟨?_, hnN⟩
      filter_upwards [hTeq N] with K hEq
      have hmem : n ∈ (S K).filter (fun n => n ≤ N) := by
        rw [hEq]
        exact hnT
      exact (Finset.mem_filter.mp hmem).1
  -- Each stable prefix is good.
  have hgood : ∀ N, GoodPrefix f N (T N) := by
    intro N
    have hlarge : ∀ᶠ K in U,
        GoodPrefix f N ((S K).filter (fun n => n ≤ N)) := by
      filter_upwards [hU (Ici_mem_atTop N)] with K hK
      exact (hS K).2.filter_le hK
    have hboth : ∀ᶠ K in U,
        GoodPrefix f N ((S K).filter (fun n => n ≤ N)) ∧
          (S K).filter (fun n => n ≤ N) = T N := hlarge.and (hTeq N)
    obtain ⟨K, hKgood, hKeq⟩ := hboth.exists
    rwa [hKeq] at hKgood
  have hTeqself : ∀ N, (T N).filter (fun n => n ≤ N) = T N := fun N =>
    Finset.filter_true_of_mem fun _ hx => (Set.mem_Icc.mp (hTsub N hx)).2
  refine ⟨A, ?_, ?_, ?_⟩
  · -- `A` is infinite because `f` is unbounded.
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨N, hNM, hNgt⟩ :=
      ((eventually_ge_atTop M).and
        (hf.eventually (eventually_gt_atTop ((A.ncard : ℝ))))).exists
    have hsub : A ⊆ Set.Icc 1 N := by
      intro a ha
      have hae : ∀ᶠ K in U, a ∈ (S K : Set ℕ) := ha
      obtain ⟨K, hK⟩ := hae.exists
      exact Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp ((hS K).1 hK)).1,
        le_trans (hM ha) hNM⟩
    have hcount : ((A ∩ Set.Icc 1 N).ncard : ℝ) = (A.ncard : ℝ) := by
      rw [Set.inter_eq_left.mpr hsub]
    have hle := (hgood N).2 N le_rfl
    rw [hTeqself N] at hle
    rw [show ((T N).card : ℝ) = ((A ∩ Set.Icc 1 N).ncard : ℝ) from by
      rw [hAeq N]; simp] at hle
    linarith
  · -- `A` is Sidon.
    intro a ha b hb c hc d hd hsum
    let N := max (max a b) (max c d)
    have hle : ∀ x ∈ ({a, b, c, d} : Set ℕ), x ∈ (T N : Set ℕ) := by
      intro x hx
      have hxA : x ∈ A := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h | h | h <;> rw [h] at * <;> assumption
      have hxN : x ∈ Set.Icc 1 N := by
        have hae : ∀ᶠ K in U, x ∈ (S K : Set ℕ) := hxA
        obtain ⟨K, hK⟩ := hae.exists
        refine Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp ((hS K).1 hK)).1, ?_⟩
        simp only [N]
        rcases hx with h | h | h | h
        · rw [h]; exact le_trans (le_max_left a b) (le_max_left _ _)
        · rw [h]; exact le_trans (le_max_right a b) (le_max_left _ _)
        · rw [h]; exact le_trans (le_max_left c d) (le_max_right _ _)
        · rw [h]; exact le_trans (le_max_right c d) (le_max_right _ _)
      have hmem := hAeq N
      have : x ∈ A ∩ Set.Icc 1 N := ⟨hxA, hxN⟩
      rwa [hmem] at this
    exact (hgood N).1 a (hle a (by simp)) b (hle b (by simp))
      c (hle c (by simp)) d (hle d (by simp)) hsum
  · -- The pointwise counting bound.
    intro N
    have hle := (hgood N).2 N le_rfl
    rw [hTeqself N] at hle
    calc f N ≤ ((T N).card : ℝ) := hle
      _ = (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
        rw [Set.inter_comm (Set.Icc 1 N) A, hAeq N]
        simp

/-- The compactness reduction in the form used by the target: a single
unbounded envelope `f` which is `≫ N ^ (1/2 - ε)` for every `ε > 0` and which
has finite-prefix domination implies `Erdos39.erdos_39`. -/
theorem erdos_39_of_envelope (f : ℕ → ℝ)
    (hf : Tendsto f atTop atTop)
    (hf_nonneg : ∀ N, 0 ≤ f N)
    (henv : ∀ ε > (0 : ℝ),
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop] f)
    (h : PrefixDomination f) : type_of% @Erdos39.erdos_39 := by
  obtain ⟨A, hAinf, hAsid, hAcnt⟩ :=
    exists_infinite_sidon_of_prefix_domination hf h
  refine ⟨A, hAinf, hAsid, ?_⟩
  intro ε hε
  refine (henv ε hε).trans_le ?_
  intro N
  rw [Real.norm_of_nonneg (hf_nonneg N),
    Real.norm_of_nonneg (Nat.cast_nonneg ((Set.Icc 1 N ∩ A).ncard))]
  exact_mod_cast hAcnt N

/-- The converse: the target produces an envelope (the counting function of the
witness) with finite-prefix domination.  Hence the reduction is exact. -/
theorem envelope_of_erdos_39 (h : type_of% @Erdos39.erdos_39) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      (∀ ε > (0 : ℝ),
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop] f) ∧
      PrefixDomination f := by
  classical
  obtain ⟨A, hAinf, hAsid, hAcnt⟩ := h
  -- Discard `0`, which does not contribute to `Icc 1 N`.
  let Apos : Set ℕ := A ∩ Set.Ioi 0
  have hApos_inf : Apos.Infinite := by
    have h := hAinf.sdiff (Set.finite_singleton (0 : ℕ))
    convert h using 1
    ext x
    simp only [Apos, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_Ioi]
    constructor
    · rintro ⟨hxA, hxpos⟩
      exact ⟨hxA, by omega⟩
    · rintro ⟨hxA, hxne⟩
      exact ⟨hxA, Nat.pos_iff_ne_zero.mpr hxne⟩
  have hApos_sidon : IsSidon Apos := hAsid.subset Set.inter_subset_left
  have hApos_count : ∀ N,
      ((Set.Icc 1 N) ∩ Apos).ncard = ((Set.Icc 1 N) ∩ A).ncard := by
    intro N
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Apos]
    constructor
    · rintro ⟨⟨h1, h2⟩, hxA, _hpos⟩
      exact ⟨⟨h1, h2⟩, hxA⟩
    · rintro ⟨⟨h1, h2⟩, hxA⟩
      exact ⟨⟨h1, h2⟩, hxA, by omega⟩
  refine ⟨fun N => (((Set.Icc 1 N) ∩ Apos).ncard : ℝ), ?_, ?_, ?_⟩
  · -- the counting function of an infinite set tends to infinity
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt b
    let n : ℕ := max 1 n₀
    have hn : b < (n : ℝ) := by
      have : n₀ ≤ n := le_max_right _ _
      exact lt_of_lt_of_le hn₀ (by exact_mod_cast this)
    obtain ⟨t, htA, htcard⟩ := hApos_inf.exists_subset_card_eq n
    have htne : t.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : t.card = 0 := by simp [hempty]
      have hn0 : n = 0 := by omega
      have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) (le_max_left 1 n₀)
      omega
    refine ⟨t.max' htne, fun N hN => ?_⟩
    have ht_sub : (t : Set ℕ) ⊆ (Set.Icc 1 N) ∩ Apos := by
      intro x hx
      have hxA : x ∈ Apos := htA hx
      have hxpos : 0 < x := hxA.2
      have hxle : x ≤ N := le_trans (t.le_max' x hx) hN
      exact ⟨Set.mem_Icc.mpr ⟨Nat.succ_le_of_lt hxpos, hxle⟩, hxA⟩
    have hcard : t.card ≤ ((Set.Icc 1 N) ∩ Apos).ncard := by
      simpa using Set.ncard_le_ncard ht_sub (Set.toFinite _)
    rw [htcard] at hcard
    have : (n : ℝ) ≤ (((Set.Icc 1 N) ∩ Apos).ncard : ℝ) := by
      exact_mod_cast hcard
    linarith
  · -- the required Big-O envelope
    intro ε hε
    simpa only [hApos_count] using hAcnt ε hε
  · -- finite-prefix domination
    intro K
    let S : Finset ℕ := (Apos ∩ Set.Icc 1 K).toFinite.toFinset
    refine ⟨S, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ Apos ∩ Set.Icc 1 K := by simpa [S] using hx
      exact hx'.2
    · refine ⟨?_, ?_⟩
      · exact hApos_sidon.subset (by
          intro x hx
          have hx' : x ∈ Apos ∩ Set.Icc 1 K := by simpa [S] using hx
          exact hx'.1)
      · intro N hN
        have hset : ((S.filter (fun n => n ≤ N) : Finset ℕ) : Set ℕ)
            = (Set.Icc 1 N) ∩ Apos := by
          ext x
          simp only [S, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
            Set.mem_inter_iff, Set.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hxA, hxpos⟩, hx1, _hxK⟩, hxN⟩
            exact ⟨⟨hx1, hxN⟩, hxA, hxpos⟩
          · rintro ⟨⟨hx1, hxN⟩, hxA, hxpos⟩
            exact ⟨⟨⟨hxA, hxpos⟩, hx1, le_trans hxN hN⟩, hxN⟩
        change (((Set.Icc 1 N) ∩ Apos).ncard : ℝ)
            ≤ ((S.filter (fun n => n ≤ N)).card : ℝ)
        rw [← hset, Set.ncard_coe_finset]

end Erdos39Deep
