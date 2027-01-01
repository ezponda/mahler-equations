import ArticleOne.BRank
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {I : Type} [Fintype I]

theorem lift_independent {u : I → ℕ → K} (h : Independent u) {m : ℕ} (hm : 0 < m) :
    Independent (fun i => liftSeq m (u i)) := by
  rintro c ⟨T,ht,p⟩
  apply h c
  refine ⟨T,ht,?_⟩
  intro i j hi hj eq
  change i ≡ j [MOD T] at eq
  simpa only [liftSeq,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hm] using
    p (m*i) (m*j) (Nat.mul_pos hm hi) (Nat.mul_pos hm hj) (eq.mul_left m)

theorem band_span {E : Type} [AddCommGroup E] [Module K E]
    (f : ℕ → E) (P : ℕ → Prop) (N c : ℕ)
    (step : ∀ m, P m → m < N → f m ∈ Submodule.span K
      (f '' {j | P j ∧ m < j ∧ j ≤ c*m}))
    (hc : 0 < c) (m : ℕ) (pm : P m) (bound : m < c*N) :
    f m ∈ Submodule.span K (f '' {j | P j ∧ N ≤ j ∧ j < c*N}) := by
  by_cases small : m < N
  · refine (Submodule.span_le.mpr ?_) (step m pm small)
    rintro _ ⟨j,⟨pj,lt,le⟩,rfl⟩
    exact band_span f P N c step hc j pj (lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left small hc))
  · exact Submodule.subset_span ⟨m,⟨pm,le_of_not_gt small,bound⟩,rfl⟩
termination_by N-m
decreasing_by omega
end I6B
