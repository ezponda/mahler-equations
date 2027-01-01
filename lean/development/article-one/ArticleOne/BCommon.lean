import ArticleOne.BCoordinates
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r d h h' d' : ℕ}

abbrev Common (a : ℕ) := MvPolynomial (Fin a) (Polynomial K)
def Good (h d : ℕ) (p : Common a) := p.totalDegree ≤ d ∧ ∀ s, (p.coeff s).natDegree ≤ h

theorem Good.mul {p q : Common a} (hp : Good h d p) (hq : Good h' d' q) :
    Good (h+h') (d+d') (p*q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),?_⟩
  intro s
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp.2 _) (hq.2 _))

theorem good_one : Good 0 0 (1 : Common a) := by
  refine ⟨by simp,?_⟩
  intro s
  rw [coeff_one]
  split <;> simp

theorem good_lead (v : Fin r → K) (P : MvPolynomial (Fin r) (Common a))
    (p : ∀ s ∈ P.support, Good h d (P.coeff s)) : Good h d (lead v P) := by
  rw [lead_sum]
  have term (s) (hs : s ∈ P.support) :
      Good h d (if Finsupp.degree s = P.totalDegree then monoVal v s • P.coeff s else 0) := by
    split
    · have h0 : Good 0 0 (algebraMap K (Common a) (monoVal v s)) := by
        change Good 0 0 (C (Polynomial.C (monoVal v s)) : Common a)
        refine ⟨by simp,?_⟩
        intro u
        rw [coeff_C]
        split <;> simp
      rw [Algebra.smul_def]
      simpa only [zero_add] using h0.mul (p s hs)
    simp [Good]
  refine ⟨totalDegree_finsetSum_le (fun i hi => (term i hi).1),?_⟩
  intro u
  rw [coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i hi => (term i hi).2 u

theorem good_prod (c : Fin k → Common a) (hc : ∀ i, Good h d (c i)) (s : Finset (Fin k)) :
    Good (s.card*h) (s.card*d) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (good_one (a := a))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,mul_comm (c i),
      Nat.succ_mul,Nat.succ_mul]
    exact ih.mul (hc i)

theorem Good.pow {p : Common a} (hp : Good h d p) (n : ℕ) :
    Good (h*n) (d*n) (p^n) := by
  induction n with
  | zero => simpa using (good_one (a := a))
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul hp

def applyCommon (z : A) (y : Fin a → A) : Common a →ₐ[K] A :=
  { plug z y with
    commutes' := by
      intro c
      change eval₂Hom _ y (C (Polynomial.C c)) = _
      rw [eval₂Hom_C]
      exact Polynomial.aeval_C _ _ }

theorem Good.boxed (V : Vars A a m k) {p : Common a} (hp : Good h d p) :
    applyCommon V.z V.y p ∈ box V h d 0 0 := by
  rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro s hs
  change eval₂Hom _ _ (monomial s (p.coeff s)) ∈ _
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  change Polynomial.aeval V.z (p.coeff s) * _ ∈ _
  rw [(p.coeff s).as_sum_range_C_mul_X_pow,map_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,mul_assoc,← Algebra.smul_def]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨i,fun j => s j,0,0⟩,?_,by simp [Vars.term]⟩
  have E : wt (fun j => s j) ≤ d := by
    have H := (le_totalDegree hs).trans hp.1
    rwa [Finsupp.sum_fintype _ _ (by simp)] at H
  exact ⟨(Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (hp.2 _),E,by simp [wt],by simp [wt]⟩
end I6B.Elim
