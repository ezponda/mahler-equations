import ArticleOne.I4ContactoPrefix
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {S : Alphabet} {E : List ℤ} {N d : ℕ}

lemma splitCell (s : Cells I E N d) (c : Fin N → ℤ) (f τ : I → Series) (n : ℕ) :
    PowerSeries.coeff n (aeval (formalInputs f τ) (s.poly c)) =
    ∑ i, (c i:K) * PowerSeries.coeff n (aeval (formalInputs f τ)
      (candidateTerm (s.ν i) (s.j i) 1)) := by
  rw [Cells.poly,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  have e : candidateTerm (s.ν i) (s.j i) (c i) =
      C (c i:K) * candidateTerm (s.ν i) (s.j i) 1 := by
    simp only [candidateTerm,← mul_assoc,rename_monomial,C_mul_monomial,Int.cast_one,mul_one]
  rw [e,map_mul,aeval_C]
  exact PowerSeries.coeff_C_mul _ _ _

theorem coefficientHouse [Fintype I] (hs : PrimeSet S) {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, PrefixData S (f i)) :
    ∃ (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L) (D k : ℕ) (B : ℝ),
      0 < D ∧ 2 ≤ B ∧ ∀ H M : ℕ, 0 < M → ∀ {E : List ℤ} {N d : ℕ} (s : Cells I E N d)
      (c : Fin N → ℤ) (A : ℝ), (∀ i, |(c i:ℝ)| ≤ A) → ∀ t n : ℕ, n < 2^t →
      let m := d*(k+1)*t
      ∃ x : L, (x:K) = (D:K)^m * PowerSeries.coeff n
        (aeval (formalInputs f (sectionCut hs a H M)) (s.poly c)) ∧
        IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ N*(A*((D:ℝ)*B)^m) := by
  obtain ⟨u,k,h⟩ := familyGrowth hs sol a
  obtain ⟨L,fin,D,B,p,b,ctrl⟩ := commonField u
  refine ⟨L,fin,D,k,B,p,b,?_⟩
  intro H M pm E N d s c A ca t n hn m
  let τ := sectionCut hs a H M
  let r := fun i => PowerSeries.coeff n (aeval (formalInputs f τ)
    (candidateTerm (s.ν i) (s.j i) 1))
  have w (i) : Weight u m (r i) := by
    have q := termCost (h H _ (pow_pos pm (Fintype.card S+2)))
      (smallCell (s.ν i) (s.j i) 1 (s.mem i) (L:=0) (by decide) (s.deg i)) t n hn
    rw [zero_add] at q
    exact q
  choose z eq g using fun i => ctrl _ _ (w i)
  refine ⟨∑ i, (c i:L)*((D:L)^m*z i),?_,?_,?_⟩
  · rw [splitCell,Finset.mul_sum]
    change L.val (∑ i, (c i:L)*((D:L)^m*z i)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_pow,map_intCast,map_natCast]
    change (c i:K)*((D:K)^m*(z i).val) = (D:K)^m*((c i:K)*r i)
    rw [eq,mul_left_comm]
  · exact IsIntegral.sum _ fun i _ => (isIntegral_intCast (R:=ℤ) (c i)).mul (g i).1
  intro σ
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have step (i) : ‖σ ((c i:L)*((D:L)^m*z i))‖ ≤ A*((D:ℝ)*B)^m := by
    rw [map_mul,map_mul,map_pow,map_natCast,map_intCast,norm_mul,norm_mul,norm_pow,
      Complex.norm_intCast,Complex.norm_natCast,mul_pow]
    exact mul_le_mul (ca i) (mul_le_mul_of_nonneg_left ((g i).2 σ) (by positivity))
      (by positivity) ((abs_nonneg _).trans (ca i))
  simpa using sum_le_sum (s:=univ) (fun i _ => step i)
