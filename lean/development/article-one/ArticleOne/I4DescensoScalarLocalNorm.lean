import ArticleOne.I4DescensoScalarLiouville
import Mathlib.RingTheory.Norm.Transitivity

namespace I4Descenso.Scalar
open NumberField Finset Real
open scoped Classical
noncomputable section

variable {L E : Type*} [Field L] [NumberField L] [NormedField E] [CharZero E]

private theorem absoluteIntCast (n : ℤ) : |(n:ℝ)| = (n.natAbs:ℝ) := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

private theorem archIntUpper (n : ℤ) : ‖(n:ℂ)‖ ≤ (n.natAbs:ℝ) := by
  rw [Complex.norm_intCast,absoluteIntCast]

omit [NumberField L] in
theorem scaledEvaluationUpper (β : L →+* E)
    (intUpper : ∀ n : ℤ, ‖(n:E)‖ ≤ (n.natAbs:ℝ))
    {s : ℤ} {y : L} {D : ℕ} {q : Polynomial ℤ} (deg : q.natDegree ≤ D)
    {U C : ℝ} (up : 1 ≤ U) (cp : 1 ≤ C) (sb : ‖(s:E)‖ ≤ U) (yb : ‖β y‖ ≤ C) :
    ‖β ((s:L)^D * q.eval₂ (Int.castRingHom L) y)‖ ≤
      exp (D*log U + log ((D+1:ℝ)*C^D) + uniHeight q) := by
  have upos : 0 < U := lt_of_lt_of_le zero_lt_one up
  have cpos : 0 < C := lt_of_lt_of_le zero_lt_one cp
  have mapEval : β (q.eval₂ (Int.castRingHom L) y) = q.eval₂ (Int.castRingHom E) (β y) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun n => map_intCast β n
  rw [map_mul,map_pow,map_intCast,mapEval,norm_mul,norm_pow]
  calc
    _ ≤ U^D * ((D+1:ℝ)*C^D * exp (uniHeight q)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sb _) (uniformPolynomialNorm intUpper cp yb deg)
        (norm_nonneg _) (pow_nonneg upos.le _)
    _ = _ := by
      rw [exp_add,exp_add,exp_nat_mul,exp_log upos,exp_log (by positivity : 0 < (D+1:ℝ)*C^D)]
      ring

theorem absoluteNormOfIntegral {u : L} (hint : IsIntegral ℤ u) {H : ℝ}
    (hu : ∀ w : InfinitePlace L, w u ≤ exp H) :
    ∃ n : ℤ, (n:ℚ) = Algebra.norm ℚ u ∧ (n.natAbs:ℝ) ≤ exp ((placeDegree L:ℝ)*H) := by
  let a : 𝓞 L := ⟨u,hint⟩
  let n := Algebra.norm ℤ a
  have hn : (n:ℚ) = Algebra.norm ℚ u := Algebra.coe_norm_int a
  refine ⟨n,hn,?_⟩
  have eq : (n.natAbs:ℝ) = ∏ w : InfinitePlace L, w u ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm,← hn, Rat.cast_abs, Rat.cast_intCast, absoluteIntCast]
  rw [eq]
  have sumDegree : (∑ w : InfinitePlace L, (w.mult : ℝ)*H) = (placeDegree L:ℝ)*H := by
    rw [← sum_mul,← Nat.cast_sum]
    rfl
  rw [← sumDegree,exp_sum]
  exact prod_le_prod₀ (fun _ _ => pow_nonneg (apply_nonneg _ _) _) fun w _ => by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hu w) _

/-- Local comparison by taking the norm of the cleared value and bounding
all the images except the specified embedding. Integer magnitudes are
supplied in the normalization of the target completion. -/
theorem embeddedLiouville [IsAlgClosed E] (β : L →ₐ[ℚ] E) (y : L) (D : ℕ)
    (intUpper : ∀ n : ℤ, ‖(n:E)‖ ≤ (n.natAbs:ℝ))
    {e : ℝ} (ep : 0 ≤ e)
    (intLower : ∀ n : ℤ, n ≠ 0 → exp (-(e * log (n.natAbs:ℝ))) ≤ ‖(n:E)‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : Polynomial ℤ), q.natDegree ≤ D →
      q.eval₂ (Int.castRingHom E) (β y) ≠ 0 →
      exp (- (B * (1 + uniHeight q))) ≤ ‖q.eval₂ (Int.castRingHom E) (β y)‖ := by
  have ya := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨s,snz,si⟩ := ya.exists_integral_multiple
  have sCast : (s:L) ≠ 0 := Int.cast_ne_zero.mpr snz
  have sint : IsIntegral ℤ ((s:L)*y) := by simpa [Algebra.smul_def] using si
  let U := (s.natAbs : ℝ)
  have up : 1 ≤ U := by
    change (1:ℝ) ≤ s.natAbs
    exact_mod_cast (show 1 ≤ s.natAbs from Int.natAbs_pos.mpr snz)
  have upos : 0 < U := lt_of_lt_of_le zero_lt_one up
  let C₁ := max 1 (house y)
  have cp₁ : 1 ≤ C₁ := le_max_left _ _
  let embeddings : Finset (L →ₐ[ℚ] E) := univ
  have hn : embeddings.Nonempty := ⟨β,mem_univ _⟩
  let C₂ := max 1 (embeddings.sup' hn (fun τ => ‖τ y‖))
  have cp₂ : 1 ≤ C₂ := le_max_left _ _
  have sup₂ (τ : L →ₐ[ℚ] E) : ‖τ y‖ ≤ C₂ :=
    (Finset.le_sup' (fun τ : L →ₐ[ℚ] E => ‖τ y‖) (mem_univ τ)).trans (le_max_right _ _)
  let A₁ := D*log U + log ((D+1:ℝ)*C₁^D)
  let A₂ := D*log U + log ((D+1:ℝ)*C₂^D)
  have sterm : 0 ≤ D*log U := mul_nonneg (Nat.cast_nonneg _) (log_nonneg up)
  have Apos {C : ℝ} (h : 1 ≤ C) : 0 ≤ D*log U + log ((D+1:ℝ)*C^D) := by
    apply add_nonneg sterm
    exact log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) D])
      (one_le_pow₀ h))
  have A₁p : 0 ≤ A₁ := Apos cp₁
  have A₂p : 0 ≤ A₂ := Apos cp₂
  let N := (placeDegree L:ℝ)
  let m := ((embeddings.erase β).card:ℝ)
  have Np : 0 ≤ N := Nat.cast_nonneg _
  have mp : 0 ≤ m := Nat.cast_nonneg _
  let B := 1 + e*N*(1+A₁) + m*(1+A₂) + D*log U
  have Bp : 0 < B := by unfold B; positivity
  refine ⟨B,Bp,?_⟩
  intro q qd qnz
  let a := q.eval₂ (Int.castRingHom L) y
  let u := (s:L)^D * a
  let b := q.eval₂ (Int.castRingHom E) (β y)
  have hβ : β a = b := by
    unfold a b
    change β.toRingHom (q.eval₂ (Int.castRingHom L) y) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun n => map_intCast β n
  have unz : u ≠ 0 := mul_ne_zero (pow_ne_zero _ sCast)
    (fun z => qnz (show b = 0 by rw [← hβ,z,map_zero]))
  have h₁ (w : InfinitePlace L) : w u ≤ exp (A₁ + uniHeight q) := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact scaledEvaluationUpper w.embedding archIntUpper qd up cp₁
      (by rw [Complex.norm_intCast,absoluteIntCast])
      ((norm_embedding_le_house y w.embedding).trans (le_max_right _ _))
  have h₂ (τ : L →ₐ[ℚ] E) : ‖τ u‖ ≤ exp (A₂ + uniHeight q) :=
    scaledEvaluationUpper τ.toRingHom intUpper qd up cp₂ (intUpper _) (sup₂ τ)
  obtain ⟨n,normeq,nup⟩ := absoluteNormOfIntegral (integralScaledEvaluation sint qd) h₁
  have nnz : n ≠ 0 := by
    intro nz
    rw [nz,Int.cast_zero] at normeq
    exact (Algebra.norm_ne_zero_iff.mpr unz) normeq.symm
  have product : (n:E) = ∏ τ : L →ₐ[ℚ] E, τ u := by
    calc
      (n:E) = algebraMap ℚ E (Algebra.norm ℚ u) := by
        change (n:E) = ((Algebra.norm ℚ u : ℚ):E)
        rw [← normeq,Rat.cast_intCast]
      _ = _ := Algebra.norm_eq_prod_embeddings ℚ E u
  have bound : ‖(n:E)‖ ≤ ‖β u‖ * exp (m * (A₂ + uniHeight q)) := by
    rw [product,← Finset.mul_prod_erase embeddings (fun τ => τ u) (mem_univ β),norm_mul,exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_prod,← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    exact fun τ _ => h₂ τ
  have hb : ‖β u‖ ≤ U^D * ‖b‖ := by
    unfold u
    rw [map_mul,map_pow,hβ,map_intCast,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (intUpper _) _) (norm_nonneg _)
  have lm := log_le_log (by exact_mod_cast Int.natAbs_pos.mpr nnz) nup
  rw [log_exp] at lm
  have lo : exp (-(e*N*(A₁+uniHeight q))) ≤ ‖(n:E)‖ := by
    apply le_trans (b := exp (-(e * log (n.natAbs:ℝ)))) _ (intLower n nnz)
    apply exp_le_exp.mpr
    rw [mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left lm ep)
  let cost := e*N*(A₁ + uniHeight q) + m*(A₂ + uniHeight q) + D*log U
  have target : exp (-cost) ≤ ‖b‖ := by
    have ub := bound.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    have h := lo.trans ub
    have eqpow : U^D = exp (D * log U) := by rw [exp_nat_mul,exp_log upos]
    rw [eqpow] at h
    have fac : exp (D*log U) * ‖b‖ * exp (m*(A₂+uniHeight q)) =
        ‖b‖ * exp (m*(A₂+uniHeight q) + D*log U) := by
      rw [exp_add]
      ring
    rw [fac] at h
    have denom := exp_pos (m*(A₂+uniHeight q) + D*log U)
    apply (div_le_iff₀ denom).mpr at h
    rw [← exp_sub] at h
    convert h using 2
    unfold cost
    ring
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans target
  have hp : 0 ≤ uniHeight q := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  have ha : A₁ + uniHeight q ≤ (1+A₁) * (1+uniHeight q) := by nlinarith [mul_nonneg A₁p hp]
  have hc : A₂ + uniHeight q ≤ (1+A₂) * (1+uniHeight q) := by nlinarith [mul_nonneg A₂p hp]
  have hz : D*log U ≤ (1+D*log U) * (1+uniHeight q) := by nlinarith [mul_nonneg sterm hp]
  calc
    cost ≤ e*N*((1+A₁)*(1+uniHeight q)) + m*((1+A₂)*(1+uniHeight q)) +
        (1+D*log U)*(1+uniHeight q) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (mul_nonneg ep Np))
        (mul_le_mul_of_nonneg_left hc mp)) hz
    _ = _ := by unfold B; ring

end
end I4Descenso.Scalar
