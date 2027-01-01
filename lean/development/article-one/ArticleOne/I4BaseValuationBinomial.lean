import ArticleOne.I4BaseValuationProfile
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace I4Base.Valuation
open ArticleI Finset MvPolynomial
open scoped Polynomial Classical
variable {S : Alphabet}

def choosePolynomial (k : ℕ) : K[X] :=
  Polynomial.C ((k.factorial : K)⁻¹) * descPochhammer K k

@[simp] theorem choosePolynomial_zero : choosePolynomial 0 = 1 := by
  simp [choosePolynomial]

theorem choosePolynomial_eval (n k : ℕ) :
    (choosePolynomial k).eval (n : K) = (n.choose k : K) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [choosePolynomial, div_eq_mul_inv, mul_comm]

theorem choosePolynomial_mul_X (k : ℕ) :
    Polynomial.X * choosePolynomial k =
      (k + 1 : K) • choosePolynomial (k + 1) + (k : K) • choosePolynomial k := by
  have hn : (↑(k + 1) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h : (↑(k + 1) : K) * (((k + 1).factorial : K)⁻¹) = ((k.factorial : K)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp only [choosePolynomial, Polynomial.smul_eq_C_mul,
    descPochhammer_succ_right, ← mul_assoc, ← map_mul]
  rw [← Nat.cast_one, ← Nat.cast_add, h, ← Polynomial.C_eq_natCast, map_mul]
  ring

def binomialAt (p : S) (k : ℕ) : MvPolynomial S K := Polynomial.aeval (X p) (choosePolynomial k)

def binomialProduct (a : S →₀ ℕ) : MvPolynomial S K := ∏ p : S, binomialAt p (a p)

@[simp] theorem binomialProduct_zero : binomialProduct (0 : S →₀ ℕ) = 1 := by
  simp [binomialProduct,binomialAt]

theorem binomialProduct_eval (a k : S →₀ ℕ) :
    eval (fun p => (a p : K)) (binomialProduct k) = ∏ p : S, ((a p).choose (k p) : K) := by
  rw [binomialProduct, map_prod]
  apply Finset.prod_congr rfl
  intro p _
  have read := Polynomial.aeval_algHom_apply (aeval fun p : S => (a p : K)) (X p)
    (choosePolynomial (k p))
  rw [aeval_X] at read
  have ev : Polynomial.aeval (↑(a p) : K) (choosePolynomial (k p)) =
      ((a p).choose (k p) : K) := by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self]
    exact choosePolynomial_eval (a p) (k p)
  rw [ev] at read
  simpa only [binomialAt,MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    Algebra.algebraMap_self] using read.symm

theorem binomialProduct_mul_X (a : S →₀ ℕ) (p : S) :
    X p * binomialProduct a =
      (a p + 1 : K) • binomialProduct (a + Finsupp.single p 1) + (a p : K) • binomialProduct a := by
  let R := ∏ j ∈ (univ : Finset S).erase p, binomialAt j (a j)
  have read : binomialProduct a = binomialAt p (a p) * R :=
    (Finset.mul_prod_erase univ (fun j => binomialAt j (a j)) (mem_univ p)).symm
  have bump : binomialProduct (a + Finsupp.single p 1) = binomialAt p (a p + 1) * R := by
    unfold binomialProduct R
    rw [← Finset.mul_prod_erase univ _ (mem_univ p), Finsupp.add_apply, Finsupp.single_eq_same]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]
  have first : X p * binomialAt p (a p) =
      (a p + 1 : K) • binomialAt p (a p + 1) + (a p : K) • binomialAt p (a p) := by
    simpa only [binomialAt, map_mul, Polynomial.aeval_X, map_add, map_smul] using
      congrArg (Polynomial.aeval (X p)) (choosePolynomial_mul_X (a p))
  rw [read,bump,← mul_assoc,first,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem binomialProduct_span : Submodule.span K (Set.range (@binomialProduct S)) = ⊤ := by
  let M := Submodule.span K (Set.range (@binomialProduct S))
  have mem (a : S →₀ ℕ) : binomialProduct a ∈ M := Submodule.subset_span ⟨a,rfl⟩
  have more (p : S) (P : MvPolynomial S K) (hp : P ∈ M) : X p * P ∈ M := by
    refine Submodule.span_induction (p := fun P _ => X p * P ∈ M) ?_ ?_ ?_ ?_ hp
    · rintro Q ⟨a,rfl⟩
      rw [binomialProduct_mul_X]
      exact M.add_mem (M.smul_mem _ (mem _)) (M.smul_mem _ (mem _))
    · rw [mul_zero]; exact M.zero_mem
    · intro P Q _ _ h₁ h₂
      rw [mul_add]
      exact M.add_mem h₁ h₂
    · intro c P _ h
      rw [mul_smul_comm]
      exact M.smul_mem c h
  apply eq_top_iff.mpr
  intro P hpTop
  clear hpTop
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa [binomialProduct_zero,smul_eq_C_mul] using M.smul_mem c (mem (0 : S →₀ ℕ))
  | add P Q hp hq => exact M.add_mem hp hq
  | mul_X P p hp => simpa only [mul_comm P] using more p P hp

theorem binomialExpansion (P : MvPolynomial S K) :
    ∃ c : (S →₀ ℕ) →₀ K, Finsupp.linearCombination K binomialProduct c = P := by
  rw [← LinearMap.mem_range, Finsupp.range_linearCombination, binomialProduct_span]
  exact Submodule.mem_top

end I4Base.Valuation
