import ArticleOne.BTurn
import ArticleOne.BChange
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {a r h d : ℕ}

def groupVars (a r : ℕ) : Poly (Fin a ⊕ Fin r) ≃ₐ[PowerSeries K] Table a r :=
  (renameEquiv (PowerSeries K) (Equiv.sumComm (Fin a) (Fin r))).trans
    (sumAlgEquiv _ _ _)

theorem group_C (x : PowerSeries K) : groupVars a r (C x) = C (C x) := by
  exact (groupVars a r).commutes x

theorem group_left (i : Fin a) : groupVars a r (X (.inl i)) = C (X i) := by
  simp [groupVars]

theorem group_right (i : Fin r) : groupVars a r (X (.inr i)) = X i := by
  simp [groupVars]

theorem group_eval (P : Poly (Fin a ⊕ Fin r)) (v : Fin a ⊕ Fin r → PowerSeries K) :
    tableEval (groupVars a r P) (fun i => v (.inl i)) (fun j => v (.inr j)) = eval v P := by
  unfold tableEval
  induction P using MvPolynomial.induction_on with
  | C x => rw [group_C,eval₂Hom_C,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    cases i with
    | inl i => rw [group_left,eval₂Hom_C,eval_X]
    | inr i => rw [group_right,eval₂Hom_X']

def bounded (h d : ℕ) (Q : Table a r) :=
  Q.totalDegree ≤ d ∧ ∀ s, Short h (Q.coeff s) ∧ (Q.coeff s).totalDegree ≤ d

theorem group_mono (s : (Fin a ⊕ Fin r) →₀ ℕ) (x : PowerSeries K) :
    ∀ d, (monomial s x).totalDegree ≤ d → Short h (monomial s x) →
      bounded h d (groupVars a r (monomial s x)) := by
  apply induction_on_monomial (motive := fun P : Poly (Fin a ⊕ Fin r) =>
    ∀ d, P.totalDegree ≤ d → Short h P → bounded h d (groupVars a r P))
  · intro x d _ p
    have H := p 0
    rw [coeff_C,ite_eq_left rfl] at H
    rw [group_C]
    refine ⟨by simp,?_⟩
    intro m
    rw [coeff_C]
    split
    · refine ⟨?_,by simp⟩
      intro t
      rw [coeff_C]
      split
      · exact H
      exact low_zero
    exact ⟨by intro t; simpa using (low_zero (h := h)),by simp⟩
  intro P i ih d le p
  by_cases z : P = 0
  · rw [z,zero_mul,map_zero]
    exact ⟨by simp,fun _ => ⟨by intro t; simpa using (low_zero (h := h)),by simp⟩⟩
  rw [totalDegree_mul_of_isDomain z (X_ne_zero _),totalDegree_X] at le
  have H := ih P.totalDegree le_rfl (by
    intro m
    have := p (m+Finsupp.single i 1)
    rwa [coeff_mul_X] at this)
  rw [map_mul]
  cases i with
  | inl i =>
    rw [group_left,mul_comm]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact H.1.trans (by omega)),?_⟩
    intro m
    rw [coeff_C_mul,mul_comm]
    refine ⟨?_,(totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact (Nat.add_le_add_right (H.2 m).2 1).trans le)⟩
    intro t
    rw [coeff_mul_X']
    split
    · exact (H.2 m).1 _
    exact low_zero
  | inr i =>
    rw [group_right]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact (Nat.add_le_add_right H.1 1).trans le),?_⟩
    intro m
    rw [coeff_mul_X']
    split
    · exact ⟨(H.2 _).1,(H.2 _).2.trans (by omega)⟩
    exact ⟨by intro t; simpa using (low_zero (h := h)),by simp⟩

theorem group_bound (P : Poly (Fin a ⊕ Fin r)) (l : Short h P) (b : P.totalDegree ≤ d) :
    TableBound h d (groupVars a r P) := by
  have H (s) (hs : s ∈ P.support) :
      bounded h d (groupVars a r (monomial s (P.coeff s))) := by
    apply group_mono
    · exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hs).trans b)
    intro m
    rw [coeff_monomial]
    split
    · exact l s
    exact low_zero
  rw [P.as_sum,map_sum]
  refine ⟨totalDegree_finsetSum_le (fun i hi => (H i hi).1),?_⟩
  intro s _
  rw [coeff_sum]
  exact ⟨short_sum _ _ (fun i hi => ((H i hi).2 s).1),
    totalDegree_finsetSum_le (fun i hi => ((H i hi).2 s).2)⟩
end I6B.Elim
