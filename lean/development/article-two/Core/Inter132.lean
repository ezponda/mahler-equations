import Core.Cancel131
namespace II132
open MvPolynomial II129 II131
variable {K I : Type} [Field K] [Infinite K] [DecidableEq I]
def additive (P : MvPolynomial I K) :=
  ∀ x y, eval (x+y) P = eval x P + eval y P
omit [Infinite K] in
theorem axisAdd {P : MvPolynomial I K} (a : additive P) (i : I) :
    AdditiveEval (axis P i) := by
  intro x y
  rw [axisEval,axisEval,axisEval,Pi.single_add,a]
theorem parallel {P : MvPolynomial I K} (a : additive P) (i : I) (x : I → K) :
    (aeval (fun j => (Pi.single i Polynomial.X : I → Polynomial K) j + Polynomial.C (x j)) P : Polynomial K) =
    axis P i + Polynomial.C (eval x P) := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_add,axisEval,Polynomial.eval_C,← a]
  generalize P = Q
  induction Q using induction_on with
  | C b => simp [Polynomial.algebraMap_eq]
  | add P Q h g => rw [map_add,Polynomial.eval_add,h,g,map_add]
  | mul_X P j h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul,aeval_X,eval_X,Polynomial.eval_add,Polynomial.eval_C]
    by_cases e : j = i <;> simp [e]
theorem relation [Fintype I] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {P Q : MvPolynomial I K} (a : additive P) (b : additive Q) (irr : Irreducible P)
    (ker : ∀ x, eval x P = 0 → eval x Q = 0) (i : I)
    (pos : 0 < (axis P i).natDegree) (bound : (axis Q i).natDegree ≤ p * (axis P i).natDegree) :
    ∃ u v : K, ∀ x, eval x Q = u * eval x P + v * (eval x P)^p := by
  have dvd : P ∣ Q := by
    have pr : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr (irreducible_iff_prime.mp irr)
    rw [← Ideal.mem_span_singleton,← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) (Ideal.span {P}),
      mem_vanishingIdeal_iff]
    intro x hx
    exact ker x ((mem_zeroLocus_iff.mp hx) P (Ideal.subset_span (by simp)))
  obtain ⟨u,v,h⟩ := lines p _ _ (axisAdd a i) (axisAdd b i) pos bound
  refine ⟨u,v,fun x => h _ _ ?_⟩
  rw [← parallel a,← parallel b]
  exact map_dvd _ dvd
theorem nonzero (p : ℕ) [Fact p.Prime] [CharP K p] {P Q : MvPolynomial I K}
    {u v : K} (e : ∀ x, eval x Q = u * eval x P + v * (eval x P)^p)
    (j : I) (lin : (axis Q j).coeff 1 ≠ 0) : u ≠ 0 := by
  intro h
  have E : axis Q j = Polynomial.C v * (axis P j)^p := by
    apply Polynomial.funext
    intro t
    rw [axisEval,e,h,zero_mul,zero_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,axisEval]
  apply lin
  have d : Polynomial.derivative (axis Q j) = 0 := by
    rw [E,Polynomial.derivative_C_mul,Polynomial.derivative_pow,CharP.cast_eq_zero,map_zero,zero_mul,zero_mul,mul_zero]
  simpa [Polynomial.coeff_derivative] using congrArg (fun F : Polynomial K => F.coeff 0) d
theorem intertwine [Fintype I] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {P Q : MvPolynomial I K} (a : additive P) (b : additive Q) (irr : Irreducible P)
    (ker : ∀ x, eval x P = 0 → eval x Q = 0) (i : I)
    (pos : 0 < (axis P i).natDegree) (bound : (axis Q i).natDegree ≤ p * (axis P i).natDegree)
    (lin : ∃ j, (axis Q j).coeff 1 ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ Q = C u * P + C v * P^p := by
  obtain ⟨u,v,e⟩ := relation p a b irr ker i pos bound
  obtain ⟨j,l⟩ := lin
  refine ⟨u,v,nonzero p e j l,MvPolynomial.funext fun x => ?_⟩
  rw [e,map_add,map_mul,map_mul,eval_C,eval_C,map_pow]
