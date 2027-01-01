import trust.Interfaces
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Lemma `ev` (minimal sums) from Evertse's corollary

The candidate layer states Lemma `ev` of Article I (`paper/normal.tex`, "Minimal sums") as the
named hypothesis `CandidateI.Thin.MinimalSumsHypothesis S`. The stable development proves the
same lemma, for a fixed index type, from Evertse's corollary (`PrimitiveBandFiniteness`,
`ArticleI.Manuscript.minimalIntegerSumRatios`). This module proves the candidate form, uniformly
in the length bound and for finite families indexed by finsets of arbitrary types, from
`CandidateTrust.EvertseInterface`:

* `statement_of_evertse : EvertseInterface → ∀ S, PrimeSet S → Statement S` (CONDITIONAL on
  `EvertseInterface`, i.e. on Evertse 1984, Corollary 1, for rational integers);
* `bS_eq`: `|y| ∏_{p ∈ S} |y|_p` is the part of `|y|` prime to `S` (`outsideBandMass`);
* `ht_eq`: the height of `a / b` in lowest terms is `bandRatioHeight a b`.

`Statement`, `bS` and `ht` are verbatim copies of `CandidateI.Thin.MinimalSumsHypothesis`,
`CandidateI.Thin.bS` and `CandidateI.Thin.ht` (`lean/candidate-r9-r11/CandidateI/Thin/NoRelations.lean`,
31 December 2026), so `Statement S = MinimalSumsHypothesis S` should hold by `rfl`; that check
needs the candidate module's olean and is left to the integration.
-/

namespace CandidateTrust.MinimalSums
open Finset Filter ArticleI ArticleI.Manuscript

noncomputable section

/-- Copy of `CandidateI.Thin.bS`: `b(y) = |y| ∏_{p∈S} |y|_p`. -/
def bS (S : Finset ℕ) (y : ℤ) : ℚ := |(y : ℚ)| * ∏ p ∈ S, padicNorm p (y : ℚ)

/-- Copy of `CandidateI.Thin.ht`: `ht(a/b) = max(|a|, |b|)` in lowest terms. -/
def ht (r : ℚ) : ℕ := max r.num.natAbs r.den

/-- Copy of `CandidateI.Thin.MinimalSumsHypothesis` (Lemma `ev`). -/
def Statement (S : Finset ℕ) : Prop :=
  ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∀ len : ℕ, ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    ∀ (α : Type) [DecidableEq α] (T : Finset α) (y : α → ℤ), T.card ≤ len →
      (∀ i ∈ T, y i ≠ 0) → ∑ i ∈ T, y i = 0 →
      (∀ J ⊆ T, J.Nonempty → J ≠ T → ∑ i ∈ J, y i ≠ 0) →
      ((∏ i ∈ T, bS S (y i) : ℚ) : ℝ) ≤ L ^ γ →
      ∀ i ∈ T, ∀ j ∈ T, (ht ((y i : ℚ) / y j) : ℝ) ≤ L ^ (γ + ε)

theorem bS_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (y : ℤ) (hy : y ≠ 0) :
    bS S y = (outsideBandMass S y.natAbs : ℚ) := by
  classical
  have n0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have habs : |(y : ℚ)| = (y.natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnorm : ∀ p ∈ S, padicNorm p (y : ℚ) = ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ := by
    intro p hp
    have := Fact.mk (hS p hp)
    have e : padicNorm p (y : ℚ) = padicNorm p (y.natAbs : ℚ) := by
      rcases Int.natAbs_eq y with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, padicNorm.neg]
    rw [e, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast n0), padicValRat.of_nat,
      Nat.factorization_def _ (hS p hp), _root_.zpow_neg, _root_.zpow_natCast]
  have hsub : ∏ p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ =
      ∏ p ∈ y.natAbs.primeFactors with p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p)⁻¹ := by
    rw [Finset.filter_mem_eq_inter]
    symm
    apply Finset.prod_subset Finset.inter_subset_right
    intro p hpS hnot
    have hpf : p ∉ y.natAbs.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨h, hpS⟩)
    have hz : y.natAbs.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hz, pow_zero, inv_one]
  have hA : ∏ p ∈ y.natAbs.primeFactors with p ∈ S, ((p : ℚ) ^ y.natAbs.factorization p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hn : (y.natAbs : ℚ) = ∏ p ∈ y.natAbs.primeFactors, (p : ℚ) ^ y.natAbs.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization n0]
    push_cast
    rfl
  unfold bS outsideBandMass
  rw [habs, Finset.prod_congr rfl hnorm, hsub, hn,
    ← Finset.prod_filter_mul_prod_filter_not y.natAbs.primeFactors (· ∈ S),
    Finset.prod_inv_distrib, mul_comm, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  push_cast
  rfl

theorem ht_eq (a b : ℤ) (hb : b ≠ 0) : ht ((a : ℚ) / b) = bandRatioHeight a b := by
  unfold ht bandRatioHeight
  set g := Nat.gcd a.natAbs b.natAbs with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  obtain ⟨a', ha'⟩ : (g : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨b', hb'⟩ : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have na : a'.natAbs = a.natAbs / g := by
    rw [ha', Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ g0]
  have nb : b'.natAbs = b.natAbs / g := by
    rw [hb', Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ g0]
  have cop : Nat.Coprime a'.natAbs b'.natAbs := by
    rw [na, nb]
    exact Nat.coprime_div_gcd_div_gcd g0
  have g0' : (g : ℚ) ≠ 0 := by exact_mod_cast g0.ne'
  have q : (a : ℚ) / b = (a' : ℚ) / b' := by
    rw [ha', hb']
    push_cast
    exact mul_div_mul_left _ _ g0'
  have b'0 : b' ≠ 0 := by
    rintro rfl
    exact hb (by rw [hb', mul_zero])
  rw [q, ← na, ← nb]
  rcases lt_or_gt_of_ne b'0 with hneg | hpos
  · have hp : (0 : ℤ) < -b' := neg_pos.mpr hneg
    have c' : Nat.Coprime (-a').natAbs (-b').natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_neg]
      exact cop
    have e : (a' : ℚ) / b' = ((-a' : ℤ) : ℚ) / ((-b' : ℤ) : ℚ) := by
      push_cast
      rw [neg_div_neg_eq]
    have hd := (Rat.den_div_eq_of_coprime hp c').trans (Int.natAbs_of_nonneg hp.le).symm
    have hd' : (((-a' : ℤ) : ℚ) / ((-b' : ℤ) : ℚ)).den = (-b').natAbs := by exact_mod_cast hd
    rw [e, Rat.num_div_eq_of_coprime hp c', hd', Int.natAbs_neg, Int.natAbs_neg]
  · have hd := (Rat.den_div_eq_of_coprime hpos cop).trans (Int.natAbs_of_nonneg hpos.le).symm
    have hd' : ((a' : ℚ) / (b' : ℚ)).den = b'.natAbs := by exact_mod_cast hd
    rw [Rat.num_div_eq_of_coprime hpos cop, hd']

/-- **Lemma `ev`, CONDITIONAL on `EvertseInterface`.** The candidate form of the minimal-sums
lemma, uniform in the length bound, follows from Evertse's corollary through the stable
`minimalIntegerSumRatios`. -/
theorem statement_of_evertse (h : EvertseInterface) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Statement S := by
  classical
  intro γ ε hγ hε len
  have ev : ∀ k ∈ Finset.range (len + 1), ∀ᶠ L : ℝ in atTop, ∀ y : Fin k → ℤ, (∀ i, y i ≠ 0) →
      MinimalZeroBlock y univ → ((∏ i, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L ^ γ →
      ∀ i j, (bandRatioHeight (y i) (y j) : ℝ) ≤ L ^ (γ + ε) := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Filter.Eventually.of_forall fun L y _ _ _ i => i.elim0
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact minimalIntegerSumRatios S (h S hS k) γ ε hγ hε
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset _).mpr ev)
  refine ⟨L₀, fun L hL α _ T y hcard hy hsum hmin hmass i hi j hj => ?_⟩
  have key := hL₀ L hL T.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard))
  let e : T ≃ Fin T.card := T.equivFin
  let z : Fin T.card → ℤ := fun m => y (e.symm m)
  have ze : ∀ x : T, z (e x) = y x := fun x => by simp [z]
  let emb : Fin T.card ↪ α := ⟨fun m => (e.symm m : α), fun m m' hm => e.symm.injective (Subtype.ext hm)⟩
  have hz : ∀ m, z m ≠ 0 := fun m => hy _ (e.symm m).2
  have sumz : ∑ m, z m = ∑ x ∈ T, y x := by
    rw [← Finset.sum_coe_sort T y]
    exact Equiv.sum_comp e.symm (fun x : T => y x)
  have block : MinimalZeroBlock z univ := by
    refine ⟨⟨e ⟨i, hi⟩, mem_univ _⟩, sumz.trans hsum, fun U hU hne => ?_⟩
    have hJ : ∑ x ∈ U.map emb, y x = ∑ m ∈ U, z m := Finset.sum_map U emb y
    rw [← hJ]
    apply hmin
    · intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e.symm m).2
    · exact hne.map
    · intro hJT
      apply hU.2
      intro m _
      have hm : (e.symm m : α) ∈ U.map emb := by
        rw [hJT]
        exact (e.symm m).2
      obtain ⟨m', hm', hm'eq⟩ := Finset.mem_map.mp hm
      have : m' = m := e.symm.injective (Subtype.ext hm'eq)
      exact this ▸ hm'
  have prodT : ∏ x ∈ T, bS S (y x) = ((∏ m, outsideBandMass S (z m).natAbs : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl fun x hx => bS_eq S hS (y x) (hy x hx), ← Nat.cast_prod,
      ← Finset.prod_coe_sort T (fun x => outsideBandMass S (y x).natAbs)]
    congr 1
    exact (Equiv.prod_comp e.symm (fun x : T => outsideBandMass S (y x).natAbs)).symm
  have mass : ((∏ m, outsideBandMass S (z m).natAbs : ℕ) : ℝ) ≤ L ^ γ := by
    rw [prodT, Rat.cast_natCast] at hmass
    exact hmass
  have r := key z hz block mass (e ⟨i, hi⟩) (e ⟨j, hj⟩)
  rw [ze, ze] at r
  rw [ht_eq _ _ (hy j hj)]
  exact r

end

end CandidateTrust.MinimalSums
