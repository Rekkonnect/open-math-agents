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

open Filter
open scoped Topology

open Finset in
private lemma sum_ge_tri (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction hn : D.card generalizing D with
  | zero => simp
  | succ m ih =>
    have hne : D.Nonempty := card_pos.mp (by omega)
    let M := D.max' hne
    have hM : M ∈ D := max'_mem D hne
    have hle : D.card ≤ M :=
      (card_le_card (t := Icc 1 M) fun x hx => mem_Icc.mpr ⟨hD x hx, le_max' D x hx⟩).trans (by simp)
    have hih := ih (D.erase M) (fun x hx => hD x (mem_of_mem_erase hx)) (by rw [card_erase_of_mem hM, hn]; omega)
    rw [← add_sum_erase _ _ hM]
    nlinarith

open Finset in
private lemma sidon_lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0; simp [subset_empty.mp (by simpa using hA)]
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have hu_nn : 0 ≤ u := by positivity
  have hr_gt : u < r := by exact_mod_cast Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by have := Nat.floor_le hu_nn; push_cast [r]; linarith
  by_cases hkr : k ≤ r
  · have : (k : ℝ) ≤ r := Nat.cast_le.mpr hkr; linarith [Real.sqrt_nonneg N]
  let e := A.orderIsoOfFin rfl
  let a (i : ℕ) : ℕ := if h : i < k then (e ⟨i, h⟩ : ℕ) else 0
  have ha_mono {i j} (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos (lt_trans hij hj), dif_pos hj]; exact e.strictMono hij
  have ha_mem {i} (hi : i < k) : a i ∈ A := by simp only [a, dif_pos hi]; exact (e ⟨i, hi⟩).2
  have ha_le (i : ℕ) : a i ≤ N := by
    by_cases hi : i < k
    · exact (mem_Icc.mp (hA (ha_mem hi))).2
    · simp [a, hi]
  let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 r).sigma fun d => range (k - d)
  let df (p : Σ _ : ℕ, ℕ) : ℕ := a (p.2 + p.1) - a p.2
  have hmem {p} (hp : p ∈ P) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    simp only [P, mem_sigma, mem_Icc, mem_range] at hp; omega
  have hinj : Set.InjOn df (P : Set _) := fun p1 h1 p2 h2 heq => by
    have hm1 := hmem (mem_coe.mp h1); have hm2 := hmem (mem_coe.mp h2)
    have hpair := Finset.IsSidon.eq_of_tsub hS (ha_mem hm1.2.2) (ha_mem (by omega))
      (ha_mem hm2.2.2) (ha_mem (by omega)) (ha_mono (by omega) hm1.2.2) (ha_mono (by omega) hm2.2.2) heq
    have h1' : p1.2 + p1.1 = p2.2 + p2.1 := by
      have := hpair.1; simp only [a, dif_pos hm1.2.2, dif_pos hm2.2.2] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    have h2' : p1.2 = p2.2 := by
      have := hpair.2; simp only [a, dif_pos (show p1.2 < k by omega), dif_pos (show p2.2 < k by omega)] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    cases p1; cases p2; simp only at h1' h2'; congr 1; omega
  have htri : ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 := by
    suffices 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) by omega
    induction r with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hP_card : P.card = r * k - r * (r + 1) / 2 := by
    rw [card_sigma]; simp only [card_range]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib]
      refine (sum_congr rfl fun d hd => Nat.sub_add_cancel ?_).trans (by simp [Nat.card_Icc])
      have := (mem_Icc.mp hd).2; omega
    rw [htri] at h1; exact eq_tsub_of_add_eq h1
  have h_upper : ∑ p ∈ P, df p ≤ (r * (r + 1) / 2) * N := by
    rw [sum_sigma, ← htri, sum_mul]
    refine sum_le_sum fun d hd => ?_
    have hd1 := (mem_Icc.mp hd).1; have hdr := (mem_Icc.mp hd).2
    have hadd : ∑ j ∈ range (k - d), df ⟨d, j⟩ + ∑ j ∈ range (k - d), a j =
        ∑ j ∈ range (k - d), a (j + d) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => by
        dsimp only [df]
        exact Nat.sub_add_cancel (le_of_lt (ha_mono (by omega) (by rw [mem_range] at hj; omega)))
    have h1 : ∑ j ∈ range (k - d), a (j + d) + ∑ j ∈ range d, a j = ∑ i ∈ range k, a i := by
      have := sum_range_add a d (k - d)
      rw [Nat.add_sub_of_le (by omega)] at this
      rw [this, add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring_nf
    have h2 : ∑ j ∈ range (k - d), a j + ∑ j ∈ range d, a (k - d + j) = ∑ i ∈ range k, a i := by
      have := sum_range_add a (k - d) d; rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    have htail : ∑ j ∈ range d, a (k - d + j) ≤ d * N :=
      (sum_le_sum fun j _ => ha_le _).trans_eq (by simp)
    omega
  have h_lower := sum_ge_tri (P.image df) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; have hm := hmem hp
    have := ha_mono (i := p.2) (j := p.2 + p.1) (by omega) hm.2.2; dsimp [df]; omega
  rw [card_image_of_injOn hinj, sum_image fun _ hx _ hy h => hinj hx hy h] at h_lower
  have heven : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hineq : (P.card : ℝ) ^ 2 ≤ r * (r + 1) * N := by
    have hn : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
      have : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by rw [← mul_assoc, Nat.mul_div_cancel' heven]
      linarith
    have : (P.card : ℝ) * (P.card + 1) ≤ r * (r + 1) * N := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  have hP_real : (P.card : ℝ) = r * (k : ℝ) - r * (r + 1) / 2 := by
    have hle : r * (r + 1) / 2 ≤ r * k := Nat.div_le_of_le_mul (by nlinarith)
    rw [hP_card, Nat.cast_sub hle, Nat.cast_div heven (by norm_num)]; push_cast; ring
  by_contra! hgt
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_mul hNreal.le]; norm_num
  have hsqN : (N : ℝ).sqrt ^ 2 = N := Real.sq_sqrt hNreal.le
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hP_gt : (r : ℝ) * ((N : ℝ).sqrt + u / 2) < P.card := by rw [hP_real]; nlinarith
  have h1 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 < (P.card : ℝ) ^ 2 := by
    nlinarith [show 0 ≤ (r : ℝ) * ((N : ℝ).sqrt + u / 2) by positivity]
  have hru : (N : ℝ) < r * u * (N : ℝ).sqrt := by
    have : (N : ℝ) = u * u * (N : ℝ).sqrt := by linear_combination -hsqN + (N : ℝ).sqrt * hu2.symm
    nlinarith [Real.rpow_pos_of_pos hNreal (4⁻¹ : ℝ), Real.sqrt_pos.mpr hNreal]
  nlinarith [show ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 = r ^ 2 * (N + u * (N : ℝ).sqrt + u ^ 2 / 4) by
    linear_combination (r : ℝ) ^ 2 * hsqN, show 0 ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]

open Set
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


/-- **Finite Erdős–Turán/Lindström bound.** A Sidon subset of `{1, …, N}` has
at most `√N + N^{1/4} + 1` elements. -/
theorem finite_sidon_upper (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 :=
  sidon_lindstrom N A hA hS

/-- A finite-prefix envelope cannot exceed the finite Sidon upper bound. -/
theorem PrefixDomination.le_upper {f : ℕ → ℝ} (h : PrefixDomination f) (N : ℕ) :
    f N ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  obtain ⟨S, hSsub, hSgood⟩ := h N
  have hcard : f N ≤ (S.card : ℝ) := by
    have := hSgood.2 N le_rfl
    rwa [Finset.filter_true_of_mem
      (fun x hx => (Set.mem_Icc.mp (hSsub (Finset.mem_coe.mp hx))).2)] at this
  exact hcard.trans (finite_sidon_upper N S
    (fun x hx => Finset.mem_Icc.mpr (Set.mem_Icc.mp (hSsub (Finset.mem_coe.mp hx))))
    hSgood.1)


end Erdos39Deep
