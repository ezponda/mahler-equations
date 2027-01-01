import Core.Pivot133
import Mathlib.Algebra.MvPolynomial.Monad
namespace II134
open MvPolynomial II129 II132
variable {K I : Type} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
omit [Fintype I] in
theorem twist (P : MvPolynomial I K) (σ : K ≃+* K) (i : I) :
    axis (map σ.toRingHom P) i = (axis P i).map σ.toRingHom := by
  apply Polynomial.funext
  intro t
  obtain ⟨a,rfl⟩ := σ.surjective t
  rw [axisEval,show σ a = σ.toRingHom a from rfl,Polynomial.eval_map_apply,axisEval,map_eval]
  congr 2
  ext j
  by_cases e : j = i <;> simp [e]
omit [Fintype I] [DecidableEq I] [Infinite K] in
theorem twisted (P : MvPolynomial I K) (σ : K ≃+* K) (x : I → K) :
    eval x (map σ.toRingHom P) = σ (eval (σ.symm ∘ x) P) := by
  change _ = σ.toRingHom _
  rw [map_eval]
  have e : σ.toRingHom ∘ (σ.symm ∘ x) = x := by ext; simp
  rw [e]
omit [Fintype I] [DecidableEq I] [Infinite K] in
theorem sub (L : I → MvPolynomial I K) (P : MvPolynomial I K) (x : I → K) :
    eval x (aeval L P) = eval (fun i => eval x (L i)) P := by
  induction P using induction_on with
  | C b => simp
  | add P Q a b => simp only [map_add,a,b]
  | mul_X P i a => simp only [map_mul,aeval_X,eval_X,a]
theorem full [LinearOrder I] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : AddSubgroup (I → K)) (P : MvPolynomial I K) (irr : Irreducible P)
    (locus : ∀ x, x ∈ H ↔ eval x P = 0)
    (σ : K ≃+* K) (L : I → MvPolynomial I K) (add : ∀ i, additive (L i))
    (stable : ∀ x ∈ H, (fun i => eval (σ ∘ x) (L i)) ∈ H)
    (cap : ∀ i j, (axis (L i) j).natDegree ≤ p)
    (lo : ∀ i j, i < j → (axis (L i) j).coeff 1 = 0)
    (diag : ∀ i, (axis (L i) i).coeff 1 ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ aeval L P = C u * map σ.toRingHom P + C v * (map σ.toRingHom P)^p := by
  obtain ⟨decomp,_,lin⟩ := II130.hypersurface p H P irr locus
  have ap : additive P := by
    intro x y
    rw [decomp,decomp x,decomp y,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have m := (II130.hypersurface p H P irr locus).2.1 i
    rw [Pi.add_apply,Polynomial.eval_eq_sum,Polynomial.eval_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum_def,Polynomial.sum_def,Polynomial.sum_def,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨k,rfl⟩ := m n hn
    rw [add_pow_char_pow,mul_add]
  apply II133.compose p _ _ _ _ (axis P) (fun i => axis (L i)) _ _ cap _
    (II133.triangular _ lo diag) lin
  · intro x y
    simp only [twisted]
    rw [show σ.symm ∘ (x+y) = σ.symm ∘ x + σ.symm ∘ y by ext; simp,ap,map_add]
  · intro x y
    rw [sub,sub,sub,← ap]
    rw [show (fun i => eval (x+y) (L i)) = (fun i => eval x (L i)) + (fun i => eval y (L i)) from funext fun i => add i x y]
  · exact (MulEquiv.irreducible_iff (mapEquiv I σ)).mpr irr
  · intro x hx
    rw [twisted,map_eq_zero_iff σ σ.injective] at hx
    have e := stable _ ((locus _).mpr hx)
    rw [show σ ∘ (σ.symm ∘ x) = x by ext; simp] at e
    rw [sub]
    exact (locus _).mp e
  · intro j t
    rw [sub,decomp]
    simp only [axisEval]
  · intro i
    rw [twist,Polynomial.natDegree_map_eq_of_injective σ.injective]
  · intro i j
    rw [axisEval,Pi.single_zero]
    have h := add i 0 0
    rw [zero_add] at h
    exact add_left_cancel (show eval 0 (L i) + eval 0 (L i) = eval 0 (L i) + 0 by rw [← h,add_zero])
