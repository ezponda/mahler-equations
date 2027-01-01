import RayMinimalLeadingRelation

/-! A least graded relation for triangular affine constant-matrix
dilation produces a nontrivial constant linear relation. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators MonomialOrder

set_option autoImplicit false
set_option maxHeartbeats 5600000

theorem rayLaurentAffineDependence {K F S : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype S] [LinearOrder S] (q : ℕ) (hq : 2 ≤ q) (j : K →+* F) (ι : F →+* HahnSeries ℤ K) (σ : F →+* F)
    (commute : ι.comp σ = (rayLaurentDilation K q hq).comp ι) (constants : ι.comp j = HahnSeries.C)
    (B : Matrix S S K) (b : S → F) (f : S → HahnSeries ℤ K)
    (step : ∀ i, rayLaurentDilation K q hq (f i) = ι (b i) + ∑ k, B i k • f k)
    (lead : ∀ i, MonomialOrder.degLex.degree (C (b i) + ∑ k, C ((B.map j) i k) * X k) = Finsupp.single i 1)
    (lc : ∀ i, MonomialOrder.degLex.leadingCoeff (C (b i) + ∑ k, C ((B.map j) i k) * X k) = j (B i i))
    (diagonal : ∀ i, B i i ≠ 0)
    (relation : ∃ P : MvPolynomial S F, P ≠ 0 ∧ eval₂Hom ι f P = 0) :
    ∃ c : S → K, c ≠ 0 ∧ ∃ a : F, ∑ i, c i • f i = ι a := by
  classical
  let m : MonomialOrder S := MonomialOrder.degLex
  let δ := rayLaurentDilation K q hq
  obtain ⟨P,pn,root,normal,minimal⟩ := rayMinimalLeadingRelation ι f m relation
  have read (a : K) : ι (j a) = HahnSeries.C a := DFunLike.congr_fun constants a
  have step' (i : S) : δ (f i) = ι (b i) + ∑ k, ι ((B.map j) i k) * f k := by
    simpa only [Matrix.map_apply, read, HahnSeries.C_mul_eq_smul] using step i
  let c₀ : K := ∏ i, B i i ^ (m.degree P) i
  have c₀n : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (diagonal i)
  have eigen := rayMinimalLeadingEigen q hq j ι σ commute B b f step' m lead lc diagonal P pn root normal minimal
  let v (i : S) := eval₂Hom ι f (pderiv i P)
  have eq (i : S) : ∑ k, B k i • δ (v k) = c₀ • v i := by
    simpa only [v, Matrix.map_apply, read, HahnSeries.C_mul_eq_smul] using
      raySemilinearAffine_gradientValues σ δ ι commute (B.map j) b f step' P (j c₀) eigen i
  have gradient := rayLaurentGradientRigidity q hq B c₀ c₀n v eq
  have positive : 0 < P.totalDegree := by
    by_contra! h
    have deg : m.degree P = 0 := (m.degree_eq_zero_iff_totalDegree_eq_zero).mpr (Nat.eq_zero_of_le_zero h)
    have hp := m.eq_C_of_degree_eq_zero deg
    rw [hp, eval₂Hom_C] at root
    exact pn (by rw [hp, (map_eq_zero_iff ι ι.injective).mp root, map_zero])
  let c (i : S) := (v i).coeff 0
  have derivConst (i : S) : pderiv i P = C (j (c i)) := by
    apply sub_eq_zero.mp
    by_contra hn
    have zero : eval₂Hom ι f (pderiv i P - C (j (c i))) = 0 := by
      rw [map_sub, eval₂Hom_C]
      change v i - ι (j (c i)) = 0
      rw [read, ← gradient i, sub_self]
    have lower := degLex_totalDegree_monotone (minimal _ hn zero)
    have upper := totalDegree_sub_C_le (pderiv i P) (j (c i))
    exact (not_lt_of_ge (lower.trans upper)) (rayPolynomialPartial_degree P i positive)
  have bound : P.totalDegree ≤ 1 := rayPolynomialTotalDegree_of_constantPartials _ fun i => ⟨_, derivConst i⟩
  let C₀ := P.coeff 0
  have form : P = C C₀ + ∑ i, monomial (Finsupp.single i 1) (j (c i)) := by
    ext d
    by_cases zero : d = 0
    · subst d
      simp [C₀, coeff_sum]
    · by_cases supported : d ∈ P.support
      · have dBound := (le_totalDegree supported).trans bound
        have dLe : d.degree ≤ 1 := dBound
        have de : d.degree = 1 := by
          have pp : d.degree ≠ 0 := by
            intro dz
            exact zero ((Finsupp.degree_eq_zero_iff d).mp dz)
          omega
        obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp de
        have atCoeff := congrArg (fun Q : MvPolynomial S F => Q.coeff 0) (derivConst i)
        simp only [coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one,
          coeff_C, if_pos rfl] at atCoeff
        have nz : 0 ≠ Finsupp.single i (1 : ℕ) := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        simpa [coeff_sum, coeff_monomial, Finsupp.single_left_inj, C₀, nz] using atCoeff
      · have z := notMem_support_iff.mp supported
        rw [z, MvPolynomial.coeff_add, coeff_C, if_neg (Ne.symm zero), zero_add, coeff_sum]
        symm
        apply Finset.sum_eq_zero
        intro i _
        by_cases same : Finsupp.single i 1 = d
        · have atCoeff := congrArg (fun Q : MvPolynomial S F => Q.coeff 0) (derivConst i)
          simp only [coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one,
            coeff_C, ite_true] at atCoeff
          rw [coeff_monomial, if_pos same, ← atCoeff, same, z]
        · simp [coeff_monomial, same, Ne.symm same]
  refine ⟨c, ?_, -C₀, ?_⟩
  · intro cn
    have impossible := positive
    rw [form, cn] at impossible
    simpa using impossible
  · have evaluated := congrArg (eval₂Hom ι f) form
    rw [root, map_add, eval₂Hom_C, map_sum] at evaluated
    simp only [eval₂Hom_monomial, read, HahnSeries.C_mul_eq_smul, Finsupp.prod_single_index,
      pow_one, pow_zero] at evaluated
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact evaluated.symm

end ArticleI.Manuscript
