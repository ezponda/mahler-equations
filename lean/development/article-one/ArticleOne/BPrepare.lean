import ArticleOne.BDirection
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
variable {a m k r d h : ℕ}

def lead (v : Fin r → K) (P : MvPolynomial (Fin r) R) :=
  eval (fun i => algebraMap K R (v i)) (top P)

theorem lead_sum (v : Fin r → K) (P : MvPolynomial (Fin r) R) :
    lead v P = ∑ s ∈ P.support,
      if Finsupp.degree s = P.totalDegree then monoVal v s • P.coeff s else 0 := by
  rw [lead,top,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  split
  · rw [Algebra.smul_def,monoVal,map_prod,mul_comm]
    simp only [map_pow]
  rw [zero_mul]

theorem pure (v : Fin r → K) (u : A) (s : Fin r →₀ ℕ) :
    monoVal (fun i => v i • u) s = monoVal v s • u ^ Finsupp.degree s := by
  have E : Finsupp.degree s = ∑ i, s i := Finsupp.sum_fintype s (fun _ x => x) (by simp)
  simp only [monoVal,Algebra.smul_def,mul_pow,Finset.prod_mul_distrib,
    map_prod,map_pow,E,Finset.prod_pow_eq_pow_sum]

theorem prepare {V : Vars A a m k} (f : R →ₐ[K] A) (P : MvPolynomial (Fin r) R)
    (v : Fin r → K) (i : Fin k) (x : Fin r → A)
    (hx : ∀ j, x j ∈ box V 0 0 1 1)
    (lin : ∀ j, x j - v j • V.u i ∈ box V 0 0 1 0)
    (coef : ∀ s ∈ P.support, f (P.coeff s) ∈ box V h d 0 0)
    (eq : eval₂Hom f.toRingHom x P = 0) :
    f (lead v P) ∈ box V h d 0 0 ∧
    f (lead v P)*V.u i^P.totalDegree ∈ box V h d P.totalDegree (P.totalDegree-1) := by
  rw [lead_sum,map_sum]
  constructor
  · apply Submodule.sum_mem
    intro s hs
    split
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (coef s hs)
    rw [map_zero]; exact Submodule.zero_mem _
  have E : (∑ s ∈ P.support, f (P.coeff s) * monoVal x s) = 0 := by
    conv at eq => lhs; rw [P.as_sum,map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro s _
    rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
    rfl
  rw [Finset.sum_mul,← sub_zero (∑ _ ∈ _, _),← E,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro s hs
  have le : Finsupp.degree s ≤ P.totalDegree := le_totalDegree hs
  split
  · rename_i e
    have H := mono_diff hx (fun j => (box V 0 0 1 1).smul_mem (v j) (private_mem V i)) lin s
    rw [pure,e] at H
    have mem := Submodule.neg_mem _ (box_mul (coef s hs) H)
    rw [add_zero,add_zero,zero_add,zero_add,mul_sub,neg_sub,mul_smul_comm] at mem
    rw [map_smul,smul_mul_assoc]
    exact mem
  · rename_i ne
    rw [map_zero,zero_mul,zero_sub]
    apply Submodule.neg_mem
    have H := box_mul (coef s hs) (mono_box hx s)
    rw [add_zero,add_zero,zero_add] at H
    exact box_mono H le (by omega)
end I6B.Elim
