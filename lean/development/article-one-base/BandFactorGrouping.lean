import BandDenominators
import BandBinomialShape
import BandSetup

/-! Group the actual irreducible factors of the fixed denominator, retaining multiplicities. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial UniqueFactorizationMonoid

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical Topology

/-- A normalized denominator with only two-term irreducible factors has
one full factor for each primitive direction. -/
theorem groupBinomialBandFactors (S : Alphabet) (D : MvPolynomial S K)
    (norm : constantCoeff D = 1)
    (binomial : ∀ P : MvPolynomial S K, P ∣ D → Irreducible P → P.support.card = 2) :
    ∃ (directions : Finset (S →₀ ℕ)) (d : directions → Polynomial K),
      (∀ i : directions, i.val ≠ 0 ∧ (d i).coeff 0 = 1 ∧
        ∀ k : ℕ, (∀ p : S, k ∣ i.val p) → k = 1) ∧
      D = ∏ i : directions, (Polynomial.aeval (rayMonomial S i.val) (d i) : MvPolynomial S K) ∧
      Pairwise (fun i j : directions => IsRelPrime
        (Polynomial.aeval (rayMonomial S i.val) (d i) : MvPolynomial S K)
        (Polynomial.aeval (rayMonomial S j.val) (d j) : MvPolynomial S K)) := by
  classical
  let R := MvPolynomial S K
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let F := normalizedFactors D
  let I := ↥F.toFinset
  let mult (i : I) := F.count i.val
  let P (i : I) : R := C (constantCoeff i.val)⁻¹ * i.val
  have dn : D ≠ 0 := by intro z; simpa [z] using norm
  have irr (i : I) : Irreducible i.val :=
    irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp i.property)
  have dvd (i : I) : i.val ∣ D := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp i.property)
  have kNZ (i : I) : constantCoeff i.val ≠ 0 := by
    obtain ⟨R',eq⟩ := dvd i
    rw [eq,map_mul] at norm
    exact left_ne_zero_of_mul (by rw [norm]; exact one_ne_zero)
  have assoc (i : I) : Associated (P i) i.val :=
    associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr (inv_ne_zero (kNZ i))).map C)
  have unit (i : I) : constantCoeff (P i) = 1 := by
    simp [P,map_mul,kNZ i]
  have supports (i : I) : (P i).support = i.val.support := by
    ext a
    rw [mem_support_iff,mem_support_iff]
    change mvCoeff a (C (constantCoeff i.val)⁻¹ * i.val) ≠ 0 ↔ mvCoeff a i.val ≠ 0
    rw [coeff_C_mul,mul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero (kNZ i))
  have shapes (i : I) := normalizedBinomialPrimitiveShape S (P i) (unit i)
    (by rw [supports]; exact binomial i.val (dvd i) (irr i))
  choose u f un fu up shape using shapes
  let directions := image u (univ : Finset I)
  let fibre (v : S →₀ ℕ) := (univ : Finset I).filter (fun i => u i = v)
  let d (v : S →₀ ℕ) := ∏ i ∈ fibre v, f i ^ mult i
  have evalEq (v : S →₀ ℕ) :
      (Polynomial.aeval (rayMonomial S v) (d v) : R) = ∏ i ∈ fibre v, P i ^ mult i := by
    dsimp only [d]
    rw [map_prod]
    apply prod_congr rfl
    intro i hi
    rw [map_pow,← (mem_filter.mp hi).2,← shape]
  have pNorm : constantCoeff (∏ i : I, P i ^ mult i) = 1 := by
    simp [map_prod,unit]
  have pProduct : D = ∏ i : I, P i ^ mult i := by
    apply eqOfAssociatedConstantOne norm pNorm
    apply (prod_normalizedFactors dn).symm.trans
    rw [prod_multiset_count F,← prod_coe_sort]
    exact Associated.prod _ _ _ (fun i _ => ((assoc i).symm.pow_pow))
  refine ⟨directions,fun v => d v.val,?_,?_,?_⟩
  · intro v
    obtain ⟨i,_,eq⟩ := mem_image.mp v.property
    have constant : (d v.val).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change Polynomial.evalRingHom 0 (d v.val) = 1
      simp only [d,map_prod,map_pow]
      apply prod_eq_one
      intro i _
      change (f i).eval 0 ^ mult i = 1
      rw [← Polynomial.coeff_zero_eq_eval_zero,fu,one_pow]
    exact ⟨eq ▸ un i,constant,eq ▸ up i⟩
  · calc
      D = ∏ v : directions, ∏ i ∈ fibre v.val, P i ^ mult i := by
        rw [prod_coe_sort (s := directions) (f := fun v => ∏ i ∈ fibre v, P i ^ mult i)]
        exact pProduct.trans (prod_fiberwise_of_maps_to
          (fun i _ => mem_image.mpr ⟨i,mem_univ i,rfl⟩) (fun i => P i ^ mult i)).symm
      _ = _ := prod_congr rfl fun v _ => (evalEq v.val).symm
  · intro i j ne
    rw [evalEq,evalEq]
    apply IsRelPrime.prod_left
    intro a ha
    apply IsRelPrime.prod_right
    intro b hb
    apply IsRelPrime.pow
    apply ((assoc a).irreducible_iff.mpr (irr a)).isRelPrime_iff_not_dvd.mpr
    intro div
    have e := ((assoc a).irreducible_iff.mpr (irr a)).associated_of_dvd
      ((assoc b).irreducible_iff.mpr (irr b)) div
    have ab : Associated a.val b.val := (assoc a).symm.trans (e.trans (assoc b))
    have same : a = b := by
      apply Subtype.ext
      have an := normalize_normalized_factor _ (Multiset.mem_toFinset.mp a.property)
      have bn := normalize_normalized_factor _ (Multiset.mem_toFinset.mp b.property)
      exact an.symm.trans ((normalize_eq_normalize_iff_associated.mpr ab).trans bn)
    have ai := (mem_filter.mp ha).2
    have bj := (mem_filter.mp hb).2
    apply ne
    exact Subtype.ext (ai.symm.trans ((congrArg u same).trans bj))

/-- The clustered identities of the band argument rule out an actual
fixed denominator if every irreducible factor has two terms. -/
theorem binomialBandFactorContradiction {J : Type} [Fintype J]
    (S : Alphabet) [Nonempty (↥S)] (hs : PrimeSet S)
    (D : MvPolynomial S K) (norm : constantCoeff D = 1)
    (binomial : ∀ P : MvPolynomial S K, P ∣ D → Irreducible P → P.support.card = 2)
    (T : ℕ → ℝ) (large : Filter.Tendsto T Filter.atTop Filter.atTop)
    (v : J → S → ℝ) (distinct : Function.Injective v)
    (vone : ∀ j, (∑ p : S, Real.log (p.val : ℝ)*v j p) = 1)
    (A : ℕ → MvPolynomial S K) (B : ℕ → RowRing S)
    (H : ℕ) (height : ∀ n, (A n).totalDegree ≤ H)
    (equation : ∀ n, (D : RowRing S)*B n = (A n : RowRing S))
    (cluster : ∀ ε > (0:ℝ), ∀ᶠ n in Filter.atTop,
      ∃ (U : MvPolynomial S K) (E : J → MvPolynomial S K),
        A n = D*U + ∑ j, E j ∧ ∀ j a, a ∈ (E j).support →
           dist (fun p : S => (a p : ℝ)/T n) (v j) < ε)
    (mixed : ∀ n, B n ∉ rayOperators S) : False := by
  obtain ⟨directions,d,data,product,coprime⟩ := groupBinomialBandFactors S D norm binomial
  let w (p : S) := Real.log (p.val : ℝ)
  have wpos (p : S) : 0 < w p := Real.log_pos (by exact_mod_cast (hs p p.property).one_lt)
  have mass (i : directions) : 0 < ∑ q : S, w q * i.val q := by
    have ex : ∃ p : S, i.val p ≠ 0 := by
      by_contra no
      push Not at no
      exact (data i).1 (Finsupp.ext no)
    obtain ⟨p,hp⟩ := ex
    exact (mul_pos (wpos p) (by exact_mod_cast Nat.pos_of_ne_zero hp)).trans_le
      (single_le_sum (fun q _ => mul_nonneg (wpos q).le (Nat.cast_nonneg _)) (mem_univ p))
  have rayDistinct : Function.Injective (fun i : directions =>
      fun p : S => (i.val p : ℝ)/(∑ q : S, w q * i.val q)) := by
    intro i j eq
    apply Subtype.ext
    exact primitiveBinomialDirectionUnique S i.val j.val _ _ (mass i) (mass j)
      (data i).2.2 (data j).2.2 (congrFun eq)
  exact binomialBandContradiction S Subtype.val d (fun i => (data i).1)
    (fun i => (data i).2.1) w mass rayDistinct D norm product coprime T large
    v distinct vone A B H height equation cluster mixed

end ArticleI.Manuscript
