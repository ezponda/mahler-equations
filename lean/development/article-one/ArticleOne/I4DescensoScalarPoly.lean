import ArticleOne.I4DescensoScalarPoint
import Mathlib.Algebra.MvPolynomial.Equiv

namespace I4Descenso.Scalar
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def sigma (R : Type*) [CommRing R] : MvPolynomial I R := ∑ i, X i

def sumPoly (R : Type*) [CommRing R] : Polynomial R →+* MvPolynomial I R :=
  Polynomial.eval₂RingHom C (sigma R)

omit [Fintype I] in
private theorem constantIndex_injective (i : I) : Function.Injective (fun _ : Unit => i) :=
  fun _ _ _ => Subsingleton.elim _ _

def axis {R : Type*} [CommRing R] (i : I) : MvPolynomial I R →ₐ[R] Polynomial R :=
  (uniqueAlgEquiv R Unit).toAlgHom.comp (killCompl (constantIndex_injective i))

omit [Fintype I] in
theorem axis_coeff {R : Type*} [CommRing R] (i : I) (P : MvPolynomial I R) (n : ℕ) :
    (axis i P).coeff n = P.coeff (Finsupp.single i n) := by
  rw [axis,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,coeff_uniqueAlgEquiv,coeff_killCompl,Finsupp.mapDomain_single]

omit [Fintype I] in
theorem axis_X {R : Type*} [CommRing R] (i j : I) :
    axis i (X j : MvPolynomial I R) = if j = i then Polynomial.X else 0 := by
  ext n
  rw [axis_coeff]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,coeff_X,Polynomial.coeff_X]
    have hn : Finsupp.single i n = Finsupp.single i 1 ↔ n = 1 :=
      ⟨fun h => by simpa using DFunLike.congr_fun h i,fun h => by rw [h]⟩
    simp [hn,eq_comm]
  · have neq : Finsupp.single i n ≠ Finsupp.single j 1 := by
      intro h
      simpa [Finsupp.single_apply,Ne.symm e] using DFunLike.congr_fun h j
    simp [e,coeff_X,Ne.symm neq]

theorem axis_sigma {R : Type*} [CommRing R] (i : I) :
    axis i (sigma R : MvPolynomial I R) = Polynomial.X := by
  simp [sigma,map_sum,axis_X]

theorem axis_sumPoly {R : Type*} [CommRing R] (i : I) (p : Polynomial R) :
    axis i (sumPoly R p) = p := by
  change (axis (R := R) i).toRingHom (Polynomial.eval₂ C _ p) = _
  rw [Polynomial.hom_eval₂]
  have e : (axis (R := R) i).toRingHom.comp C = Polynomial.C :=
    RingHom.ext fun r => (axis (R := R) i).commutes r
  have h : (axis (R := R) i).toRingHom (sigma R) = Polynomial.X := axis_sigma i
  rw [e,h,Polynomial.eval₂_C_X]

theorem sumPoly_degree {R : Type*} [CommRing R] {p : Polynomial R} (i : I) :
    (sumPoly R p : MvPolynomial I R).totalDegree = p.natDegree := by
  have hs : (sigma R : MvPolynomial I R).IsHomogeneous 1 := by
    exact (homogeneousSubmodule I R 1).sum_mem fun j _ => isHomogeneous_X R j
  apply le_antisymm
  · change (Polynomial.eval₂ C _ p).totalDegree ≤ _
    rw [Polynomial.eval₂_eq_sum_range]
    apply totalDegree_finsetSum_le
    intro n hn
    exact (((hs.pow n).C_mul (p.coeff n)).totalDegree_le).trans
      (by rw [one_mul]; exact Nat.lt_succ_iff.mp (mem_range.mp hn))
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [← axis_sumPoly i p,axis_coeff]
    apply coeff_eq_zero_of_totalDegree_lt
    change (sumPoly R p : MvPolynomial I R).totalDegree < (Finsupp.single i n).degree
    simpa only [Finsupp.degree_single] using hn

theorem sumPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Polynomial R) :
    MvPolynomial.map f (sumPoly R p : MvPolynomial I R) = sumPoly S (p.map f) := by
  change MvPolynomial.map f (Polynomial.eval₂ C _ p) = Polynomial.eval₂ C _ (p.map f)
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map]
  have h : (MvPolynomial.map f : MvPolynomial I R →+* MvPolynomial I S).comp C = C.comp f :=
    RingHom.ext fun r => by simp
  rw [h]
  simp [sigma]

theorem homogeneous_sumPoly {R : Type*} [CommRing R] (p : Polynomial R) :
    homogeneousComponent p.natDegree (sumPoly R p : MvPolynomial I R) =
      C p.leadingCoeff * sigma R ^ p.natDegree := by
  have hs : (sigma R : MvPolynomial I R).IsHomogeneous 1 :=
    (homogeneousSubmodule I R 1).sum_mem fun j _ => isHomogeneous_X R j
  change homogeneousComponent _ (Polynomial.eval₂ C _ p) = _
  rw [Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single p.natDegree]
  · rw [← Polynomial.leadingCoeff,homogeneousComponent_eq_self]
    simpa using (hs.pow p.natDegree).C_mul p.leadingCoeff
  · intro j hj ne
    have hh : (C (p.coeff j) * sigma R ^ j : MvPolynomial I R).IsHomogeneous j := by
      simpa using (hs.pow j).C_mul (p.coeff j)
    exact (homogeneousComponent_of_mem hh).trans (ite_eq_right (Ne.symm ne))
  · simp

theorem derivative_sumPoly (p : Polynomial ℚ) (dp : 0 < p.natDegree) (i : I) :
    pderiv i (homogeneousComponent p.natDegree (sumPoly ℚ p : MP I)) ≠ 0 := by
  rw [homogeneous_sumPoly,pderiv_C_mul,pderiv_pow]
  have hd : pderiv i (sigma ℚ : MP I) = 1 := by
    simp [sigma,map_sum,pderiv_X,Pi.single_apply,eq_comm]
  rw [hd,mul_one]
  have nz : (sigma ℚ : MP I) ≠ 0 := by
    intro h
    have he := axis_sigma (R := ℚ) i
    rw [h,map_zero] at he
    exact Polynomial.X_ne_zero he.symm
  apply mul_ne_zero (C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h; simp [h] at dp)))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr dp.ne') (pow_ne_zero _ nz)

def uniSize (p : Polynomial ℤ) := p.support.sup (fun n => (p.coeff n).natAbs)
def uniHeight (p : Polynomial ℤ) := Real.log (max 2 (uniSize p : ℝ))

omit [Fintype I] in
theorem axis_height (i : I) (P : MvPolynomial I ℤ) : uniHeight (axis i P) ≤ heightZ P := by
  have h : uniSize (axis i P) ≤ sizeZ P := by
    apply Finset.sup_le
    intro n hn
    rw [axis_coeff]
    exact le_sup (f := fun a => (P.coeff a).natAbs) (mem_support_iff.mpr (by
      rw [← axis_coeff]; exact Polynomial.mem_support_iff.mp hn))
  unfold uniHeight heightZ
  exact Real.log_le_log (by positivity) (max_le_max_left _ (by exact_mod_cast h))

omit [Fintype I] in
theorem axis_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : I)
    (P : MvPolynomial I R) : axis i (MvPolynomial.map f P) = (axis i P).map f := by
  ext n
  rw [axis_coeff,Polynomial.coeff_map,coeff_map,axis_coeff]

theorem tx_sumPoly (x : ℕ) (jp : PS) (plus : I → PS) (p : Polynomial ℚ) :
    ∃ q : Polynomial ℚ, Tx x jp plus (sumPoly ℚ p) = sumPoly ℚ q := by
  let c : ℚ →+* Polynomial ℚ := Polynomial.C
  let μ : Polynomial ℚ →+* MP I := sumPoly ℚ
  let g : I → PowerSeries (MP I) := fun i =>
    liftSeries I (plus i) + PowerSeries.C (X i)
  let f : ℚ →+* PowerSeries (MP I) := PowerSeries.C.comp C
  let w : PowerSeries (Polynomial ℚ) :=
    PowerSeries.map c (∑ i, plus i) + PowerSeries.C Polynomial.X
  let a := PowerSeries.map c jp * Polynomial.eval₂ (PowerSeries.C.comp c) w p
  refine ⟨PowerSeries.coeff x a, ?_⟩
  change PowerSeries.coeff x (liftSeries I jp * eval₂ f g (μ p)) = μ (PowerSeries.coeff x a)
  rw [← PowerSeries.coeff_map]
  congr 1
  unfold a μ
  rw [map_mul,Polynomial.hom_eval₂]
  let e := eval₂Hom f g
  change liftSeries I jp * e (sumPoly ℚ p) = _
  change _ * e (Polynomial.eval₂ C _ p) = _
  rw [Polynomial.hom_eval₂]
  have μc : (sumPoly ℚ : Polynomial ℚ →+* MP I).comp c = C :=
    RingHom.ext fun r => Polynomial.eval₂_C _ _
  have mapped (s : PS) : PowerSeries.map (sumPoly ℚ) (PowerSeries.map c s) = liftSeries I s := by
    change ((PowerSeries.map (sumPoly ℚ)).comp (PowerSeries.map c)) s = _
    rw [← PowerSeries.map_comp,μc,liftSeries]
  have coefficients : e.comp C =
      (PowerSeries.map (sumPoly ℚ)).comp (PowerSeries.C.comp c) := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply,e,eval₂Hom_C,f,PowerSeries.map_C,sumPoly,c,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
  have variableSum : e (sigma ℚ) = (PowerSeries.map (sumPoly ℚ)) w := by
    unfold e
    dsimp only [w]
    rw [map_add,mapped,PowerSeries.map_C]
    have muX : (sumPoly ℚ : Polynomial ℚ →+* MP I) Polynomial.X = sigma ℚ :=
      Polynomial.eval₂_X _ _
    simp only [muX,sigma,map_sum,eval₂Hom_X',g,sum_add_distrib,liftSeries]
  rw [mapped,coefficients,variableSum]

theorem cleared_sumPoly (i : I) (x : ℕ) (jp : PS) (plus : I → PS) (p : Polynomial ℤ)
    (d : ℕ) (P' : MvPolynomial I ℤ)
    (eq : ratPoly P' = (d:ℚ) • Tx x jp plus (ratPoly (sumPoly ℤ p))) :
    P' = sumPoly ℤ (axis i P') := by
  simp only [ratPoly,sumPoly_map] at eq
  obtain ⟨q,hq⟩ := tx_sumPoly x jp plus (p.map (Int.castRingHom ℚ))
  rw [hq, MvPolynomial.smul_eq_C_mul] at eq
  have rep : MvPolynomial.map (Int.castRingHom ℚ) P' = sumPoly ℚ (Polynomial.C (d:ℚ) * q) := by
    rw [eq,map_mul]
    congr 1
    exact (Polynomial.eval₂_C _ _).symm
  have retract := congrArg (axis i) rep
  rw [axis_map,axis_sumPoly] at retract
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [sumPoly_map,retract,rep]

end
end I4Descenso.Scalar
