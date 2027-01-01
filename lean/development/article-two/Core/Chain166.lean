import Core.Def166
noncomputable section
namespace II166
open Polynomial Finset
open scoped Classical
variable {Ω : Type} [Field Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

def chain (l : ℕ) (A B : ℕ → ℕ → Ω) (n : ℕ) (x : Fin n → Ω) (i : Fin n) :=
  ∑ k : Fin n, (A i k * x k + B i k * x k ^ l)

theorem chainAdd (A B : ℕ → ℕ → Ω) (n : ℕ) (x y : Fin n → Ω) :
    chain l A B n (x+y) = chain l A B n x + chain l A B n y := by
  ext i
  simp only [chain,Pi.add_apply,add_pow_char,mul_add,← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

def linearized (l : ℕ) [Fact l.Prime] [CharP Ω l] (A B : ℕ → ℕ → Ω) (n : ℕ) :
    (Fin n → Ω) →+ (Fin n → Ω) :=
  AddMonoidHom.mk' (chain l A B n) (chainAdd A B n)

omit [CharP Ω l] in
theorem axis (A B : ℕ → ℕ → Ω) {n : ℕ} (i k : Fin n) (x : Ω) :
    chain l A B n (Pi.single k x) i = A i k * x + B i k * x ^ l := by
  unfold chain
  rw [sum_eq_single k]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h,zero_pow hp.out.ne_zero]
  · simp

theorem poly (A B : ℕ → ℕ → Ω) {n : ℕ} (i : Fin n) :
    ∃ P : MvPolynomial (Fin n) Ω, ∀ x, linearized l A B n x i = MvPolynomial.eval x P := by
  refine ⟨∑ k : Fin n, (MvPolynomial.C (A i k) * MvPolynomial.X k +
      MvPolynomial.C (B i k) * MvPolynomial.X k ^ l), fun x => ?_⟩
  change chain l A B n x i = _
  simp [chain]

omit [Fact l.Prime] [CharP Ω l] in
theorem slope (P : Polynomial Ω) : P.derivative.eval 0 = P.coeff 1 := by
  simp [← coeff_zero_eq_eval_zero,coeff_derivative]

theorem slope_comp (P : Polynomial Ω) (a b : Ω) :
    (P.comp (C a * X + C b * X ^ l)).coeff 1 = a * P.coeff 1 := by
  rw [← slope,derivative_comp,eval_mul,eval_comp]
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hp.out.ne_zero,mul_zero,mul_zero,
    add_zero,slope P,derivative_add,derivative_mul,derivative_mul,derivative_pow]
  simp [CharP.cast_eq_zero]

variable [Infinite Ω]
theorem linearTerms (A B : ℕ → ℕ → Ω) {n : ℕ} (P : Fin n → Polynomial Ω)
    (σ : Ω ≃+* Ω) (b : Ω)
    (E : ∀ y, ∑ i, (P i).eval (linearized l A B n y i) =
      b * ∑ i, ((P i).map σ.toRingHom).eval (y i)) (k : Fin n) :
    ∑ i : Fin n, A i k * (P i).coeff 1 = b * σ ((P k).coeff 1) := by
  have H : ∑ i, (P i).comp (C (A i k) * X + C (B i k) * X ^ l) =
      C b * ∑ i, ((P i).map σ.toRingHom).comp ((Pi.single k X : Fin n → Polynomial Ω) i) := by
    apply Polynomial.funext
    intro x
    rw [eval_finsetSum,eval_mul,eval_C,eval_finsetSum]
    refine Eq.trans ?_ ((E (Pi.single k x)).trans ?_)
    · apply sum_congr rfl
      intro i _
      simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
      rw [← axis]
      rfl
    · congr 1
      apply sum_congr rfl
      intro i _
      by_cases h : i = k <;> simp [h]
  have D := congrArg (fun p : Polynomial Ω => p.coeff 1) H
  simp only [finsetSum_coeff,slope_comp,coeff_C_mul] at D
  rw [D,sum_eq_single k]
  · simp [coeff_map]
  · intro j _ h
    simp [Pi.single_eq_of_ne h,comp_zero]
  · simp

omit [Fact l.Prime] [CharP Ω l] [Infinite Ω] in
theorem largest {n : ℕ} (A : ℕ → ℕ → Ω) (T : ∀ i k, i < k → A i k = 0)
    (u : Fin n → Ω) (hu : ∃ i, u i ≠ 0) :
    ∃ i, u i ≠ 0 ∧ ∑ j : Fin n, A j i * u j = A i i * u i := by
  let S := univ.filter (fun i => u i ≠ 0)
  have ne : S.Nonempty := by simpa [S,Finset.Nonempty] using hu
  let i := S.max' ne
  refine ⟨i,(mem_filter.mp (S.max'_mem ne)).2,?_⟩
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ hj
  by_cases h : u j = 0
  · rw [h,mul_zero]
  · have l : j < i := lt_of_le_of_ne (S.le_max' j (mem_filter.mpr ⟨mem_univ _,h⟩)) hj
    rw [T j i l,zero_mul]

omit [Fact l.Prime] [CharP Ω l] [Infinite Ω] in
theorem previous {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℕ → Ω) (T : ∀ i k, i < k → A i k = 0)
    (u : Fin (n+1) → Ω) (hu : u (Fin.last n) = 1) :
    ∑ j : Fin (n+1), A j (n-1) * u j = A (n-1) (n-1) * u ⟨n-1,by omega⟩ + A n (n-1) := by
  rw [Fin.sum_univ_castSucc,hu,mul_one,Fin.val_last]
  congr 1
  let k : Fin n := ⟨n-1,by omega⟩
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · rfl
  · intro j _ hj
    have H : j.val ≠ n-1 := fun e => hj (Fin.ext e)
    rw [T _ _ (by rw [Fin.val_castSucc]; omega),zero_mul]
end II166
