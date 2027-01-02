import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoPrintedRotClasses
import ArticleOne.I4DescensoLambertBase

namespace I4Descenso.Functional
open ArticleI MvPolynomial
open scoped Classical
noncomputable section

/-- Substitution before specialization keeps the coefficient polynomials
as power series in the original variable. -/
def formalEval {F I : Type} [Field F] (f : I → PowerSeries F) :
    MvPolynomial I (Polynomial F) →+* PowerSeries F :=
  eval₂Hom Polynomial.coeToPowerSeries.ringHom f

theorem evaluateFormal {I : Type} (f : I → Series) (mem : ∀ i, f i ∈ operatorSeries)
    (σ : ArticleI.K →+* ℂ) (α : ArticleI.K) (lt : ‖σ α‖ < 1)
    (P : MvPolynomial I (Polynomial ArticleI.K)) :
    Summable (fun n => ‖Specialization.term σ (formalEval f P) (σ α) n‖) ∧
      HasSum (Specialization.term σ (formalEval f P) (σ α))
        (eval₂Hom (σ.comp (Polynomial.evalRingHom α))
          (fun i => Specialization.value σ (f i) (σ α)) P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simpa [formalEval] using
      And.intro (Specialization.polynomialAbs σ p (σ α))
        (Specialization.polynomialSum σ p α)
  | add p q hp hq =>
    have read (T U : Series) (n : ℕ) :
        Specialization.term σ (T + U) (σ α) n =
          Specialization.term σ T (σ α) n + Specialization.term σ U (σ α) n := by
      simp [Specialization.term, add_mul]
    simp only [map_add]
    rw [show Specialization.term σ (formalEval f p + formalEval f q) (σ α) =
      fun n => Specialization.term σ (formalEval f p) (σ α) n +
        Specialization.term σ (formalEval f q) (σ α) n from funext (read _ _)]
    exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_add_le _ _) (hp.1.add hq.1), hp.2.add hq.2⟩
  | mul_X p i hp =>
    have abs := Specialization.operatorConverges σ (mem i) _ lt
    simp only [map_mul, formalEval, eval₂Hom_X'] at hp ⊢
    exact ⟨by
      rw [Specialization.productTerms σ]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm hp.1 abs,
      Specialization.productSum σ hp.2 abs.of_norm.hasSum hp.1 abs⟩

private theorem trivialGenerators {I : Type} [Fintype I] (f : I → Series)
    (li : LinearIndependent ArticleI.K (cl ∘ f)) (α : ArticleI.K) :
    Ideal.span (generators f α) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨c,k,h,rfl⟩
  have hc : ∀ i, c i = 0 := by
    apply (Fintype.linearIndependent_iff.mp li) c
    have zero := (Submodule.Quotient.mk_eq_zero rational).mpr
      (show (∑ i, c i • f i) ∈ rational from
        by obtain ⟨N,D,hN,_,_⟩ := h; exact ⟨N,D,hN⟩)
    change cl (∑ i, c i • f i) = 0 at zero
    simpa only [Function.comp_apply, map_sum, map_smul] using zero
  have hzero : (∑ i, c i • f i) = 0 := by simp [hc]
  rw [hzero] at h
  obtain ⟨N,D,rep,dn,eq⟩ := h
  have nzero : N = 0 := Polynomial.coe_injective ArticleI.K (by simpa using rep.2.symm)
  have kzero : k = 0 := by
    rw [nzero,Polynomial.eval_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right dn
  simp [ArticleI.affine, hc, kzero]

/-- At every reciprocal integer in the disc the printed marked ideal
for a class-independent list is the zero ideal. -/
theorem independentAtReciprocal [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series)
    (mem : ∀ i, f i ∈ operatorSeries) (li : LinearIndependent ArticleI.K (cl ∘ f))
    (σ : ArticleI.K →+* ℂ) (b : ℕ) (hb : 2 ≤ b) :
    let _ := σ.toAlgebra
    AlgebraicIndependent ArticleI.K
      (fun i => Specialization.value σ (f i) (σ ((b : ArticleI.K)⁻¹))) := by
  let _ := σ.toAlgebra
  have ab : (2 : ℤ) ≤ |(b : ℤ)| := by
    rw [abs_of_nonneg (Int.natCast_nonneg b)]
    exact_mod_cast hb
  let j := Rat.castHom ArticleI.K
  have mark : Mark.Condition (σ.comp j) (Lambert.point (b : ℤ)) 1 := by
    rw [show σ.comp j = Rat.castHom ℂ from Subsingleton.elim _ _]
    exact Lambert.pointMark ab
  have read : j (Lambert.point (b : ℤ)) = (b : ArticleI.K)⁻¹ := by
    simp [j,Lambert.point]
  have h := (PrintedRotation.markedRankAndIdeal j _ 1 σ mark f mem).2
  rw [trivialGenerators f li, read] at h
  exact algebraicIndependent_iff.mpr fun P eq =>
    Ideal.mem_bot.mp (h ▸ RingHom.mem_ker.mpr eq)

theorem reciprocalInfinite (B : ℕ) :
    (Set.range fun b : ℕ => (((b+B : ℕ) : ArticleI.K)⁻¹)).Infinite := by
  refine Set.infinite_range_of_injective ?_
  intro a b eq
  have t := inv_injective eq
  exact Nat.add_right_cancel (Nat.cast_injective t)

/-- A polynomial-coefficient relation vanishes identically since every
coefficient vanishes at all large reciprocal integers. -/
theorem noPolynomialRelation [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series)
    (mem : ∀ i, f i ∈ operatorSeries) (li : LinearIndependent ArticleI.K (cl ∘ f))
    (σ : ArticleI.K →+* ℂ) (B : ℕ) {D : Polynomial ArticleI.K} (dn : D ≠ 0)
    (P : MvPolynomial I (Polynomial ArticleI.K))
    (zero : formalEval f P = 0) : P = 0 := by
  let _ := σ.toAlgebra
  apply MvPolynomial.ext
  intro d
  change P.coeff d = 0
  by_contra nz
  have sub : ((Set.range fun b : ℕ => (((b+(B+2) : ℕ) : ArticleI.K)⁻¹)) \ {x | D.IsRoot x}) ⊆
      {x | (P.coeff d).IsRoot x} := by
    rintro _ ⟨⟨b,rfl⟩,_⟩
    let m : ℕ := b+(B+2)
    have hm : 2 ≤ m := by dsimp [m]; omega
    let α : ArticleI.K := (m : ArticleI.K)⁻¹
    have lt : ‖σ α‖ < 1 := by
      have n : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      simpa [α, norm_inv, Complex.norm_natCast] using inv_lt_one_of_one_lt₀ n
    have e := (evaluateFormal f mem σ α lt P).2
    rw [zero] at e
    have hz : eval₂Hom (σ.comp (Polynomial.evalRingHom α))
        (fun i => Specialization.value σ (f i) (σ α)) P = 0 := by
      apply e.unique
      convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
      funext n
      simp [Specialization.term]
    let p : MvPolynomial I ArticleI.K := MvPolynomial.map (Polynomial.evalRingHom α) P
    have ev : aeval (fun i => Specialization.value σ (f i) (σ α)) p = 0 := by
      have hcomp : ((aeval (fun i => Specialization.value σ (f i) (σ α))).toRingHom).comp
          (MvPolynomial.map (Polynomial.evalRingHom α)) =
          eval₂Hom (σ.comp (Polynomial.evalRingHom α))
            (fun i => Specialization.value σ (f i) (σ α)) := by
        ext p <;> simp <;> rfl
      exact (DFunLike.congr_fun hcomp P).trans hz
    have q := (algebraicIndependent_iff.mp (independentAtReciprocal f mem li σ m hm)) p ev
    have h := congrArg (fun Q : MvPolynomial I ArticleI.K => Q.coeff d) q
    change p.coeff d = 0 at h
    change (Polynomial.evalRingHom α) (P.coeff d) = 0
    simpa only [p, coeff_map] using h
  exact (((reciprocalInfinite (B+2)).sdiff (Polynomial.finite_setOfPred_isRoot dn)).mono sub)
    (Polynomial.finite_setOfPred_isRoot nz)

end
end I4Descenso.Functional
