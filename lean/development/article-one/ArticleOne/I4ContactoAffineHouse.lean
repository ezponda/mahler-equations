import ArticleOne.I4ContactoAffineDegree
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
open ArticleI Finset NumberField MvPolynomial Real
open scoped Classical
namespace I4Contacto
noncomputable section

variable {I J : Type} [Fintype I] (L : IntermediateField ℚ K) [NumberField L]

theorem clearIntegralMultiples (s : Finset L) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ s, IsIntegral ℤ ((D:L)*x) := by
  obtain ⟨z,ne,h⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨z.natAbs,Int.natAbs_pos.mpr ne,fun x hx => ?_⟩
  have v := h x hx
  rw [Algebra.smul_def,show algebraMap ℤ L z = (z:L) by simp] at v
  rcases le_total 0 z with p|p
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg p]
    exact v
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos p,Int.cast_neg,neg_mul]
  exact v.neg

omit [Fintype I] in
theorem coeffNormLeHeight (P : MvPolynomial I ℤ) (e : I →₀ ℕ) :
    |((P.coeff e:ℤ):ℝ)| ≤ exp (height51 P) := by
  have h : (P.coeff e).natAbs ≤ P.support.sup (fun j => (P.coeff j).natAbs) := by
    by_cases he : e ∈ P.support
    · exact le_sup (f:=fun i => (P.coeff i).natAbs) he
    · rw [notMem_support_iff.mp he,Int.natAbs_zero]
      exact Nat.zero_le _
  have z : ((P.coeff e).natAbs:ℝ) ≤ ((P.support.sup (fun j => (P.coeff j).natAbs)):ℕ) := by exact_mod_cast h
  have cast : |((P.coeff e:ℤ):ℝ)| = ((P.coeff e).natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [cast,height51,exp_log (by positivity)]
  linarith

theorem substitutionHouse (q : I → MvPolynomial J L) (u : ℕ) :
    ∃ (D : ℕ) (A : ℝ), 0 < D ∧ 1 ≤ A ∧ ∀ P : MvPolynomial I ℤ, P.totalDegree ≤ u →
      IntegralHouse L (MvPolynomial.map L.val.toRingHom (C (D:L) * eval₂Hom (Int.castRingHom (MvPolynomial J L)) q P)) (A*exp (height51 P)) := by
  let T := simplex I u
  let Z (e : I →₀ ℕ) := eval₂Hom (Int.castRingHom (MvPolynomial J L)) q (monomial e (1:ℤ))
  let s := T.biUnion fun e => (Z e).support.image (Z e).coeff
  obtain ⟨D,pD,integ⟩ := clearIntegralMultiples L s
  let W := ∑ e ∈ T, ∑ j ∈ (Z e).support, ∑ σ : L →ₐ[ℚ] ℂ, ‖σ ((D:L)*(Z e).coeff j)‖
  let A := 1+T.card*W
  have pW : 0 ≤ W := by
    unfold W
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have pA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pW)
  refine ⟨D,A,pD,pA,fun P deg j => ?_⟩
  let x := (C (D:L) * eval₂Hom (Int.castRingHom (MvPolynomial J L)) q P).coeff j
  have sub : P.support ⊆ T := fun e he => (simplexMem e u).mpr ((le_totalDegree he).trans deg)
  have ex : P = ∑ e ∈ T, monomial e (P.coeff e) :=
    P.as_sum.trans (sum_subset sub (fun e _ h => by rw [notMem_support_iff.mp h,map_zero]))
  have qsum : C (D:L) * eval₂Hom (Int.castRingHom (MvPolynomial J L)) q P =
      ∑ e ∈ T, C (P.coeff e:L)*(C (D:L)*Z e) := by
    calc
      _ = C (D:L)*eval₂Hom (Int.castRingHom (MvPolynomial J L)) q (∑ e ∈ T, monomial e (P.coeff e)) := congrArg (fun Q => C (D:L) * eval₂Hom (Int.castRingHom (MvPolynomial J L)) q Q) ex
      _ = _ := by
        rw [map_sum,mul_sum]
        apply sum_congr rfl
        intro e _
        rw [show (monomial e (P.coeff e) : MvPolynomial I ℤ) =
          C (P.coeff e)*monomial e (1:ℤ) by rw [C_mul_monomial,mul_one],map_mul,eval₂Hom_C]
        rw [show Int.castRingHom (MvPolynomial J L) = C.comp (Int.castRingHom L) from Subsingleton.elim _ _]
        simp only [RingHom.comp_apply,Z]
        change C (D:L) * (C (P.coeff e:L) * Z e) = _
        ring
  have eq : x = ∑ e ∈ T, (P.coeff e:L)*((D:L)*(Z e).coeff j) := by
    unfold x
    rw [qsum,coeff_sum]
    simp only [coeff_C_mul]
  have hInt (e : I →₀ ℕ) (he : e ∈ T) : IsIntegral ℤ ((D:L)*(Z e).coeff j) := by
    by_cases hj : j ∈ (Z e).support
    · exact integ _ (mem_biUnion.mpr ⟨e,he,mem_image_of_mem _ hj⟩)
    · rw [notMem_support_iff.mp hj,mul_zero]
      exact isIntegral_zero
  have hW (σ : L →ₐ[ℚ] ℂ) (e : I →₀ ℕ) (he : e ∈ T) :
      ‖σ ((D:L)*(Z e).coeff j)‖ ≤ W := by
    by_cases hj : j ∈ (Z e).support
    · refine (single_le_sum (f:=fun σ : L →ₐ[ℚ] ℂ => ‖σ ((D:L)*(Z e).coeff j)‖)
        (fun _ _ => norm_nonneg _) (mem_univ σ)).trans ?_
      refine (single_le_sum (f:=fun j => ∑ σ : L →ₐ[ℚ] ℂ, ‖σ ((D:L)*(Z e).coeff j)‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hj).trans ?_
      exact single_le_sum (f:=fun e => ∑ j ∈ (Z e).support, ∑ σ : L →ₐ[ℚ] ℂ, ‖σ ((D:L)*(Z e).coeff j)‖)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) he
    · rw [notMem_support_iff.mp hj,mul_zero,map_zero,norm_zero]
      exact pW
  refine ⟨x,(MvPolynomial.coeff_map L.val.toRingHom _ _).symm,?_,fun σ => ?_⟩
  · rw [eq]
    exact IsIntegral.sum _ fun e he => (isIntegral_intCast _).mul (hInt e he)
  · rw [eq,map_sum]
    calc
      _ ≤ ∑ e ∈ T, ‖σ ((P.coeff e:L)*((D:L)*(Z e).coeff j))‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ T, exp (height51 P)*W := by
        apply sum_le_sum
        intro e he
        rw [map_mul,norm_mul,map_intCast,Complex.norm_intCast]
        exact mul_le_mul (coeffNormLeHeight P e) (hW σ e he) (norm_nonneg _) (exp_pos _).le
      _ ≤ A*exp (height51 P) := by
        rw [sum_const,nsmul_eq_mul]
        unfold A
        nlinarith only [pW,exp_pos (height51 P)]
