import ArticleOne.I4DescensoCarry
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Real Plan
open scoped Classical
noncomputable section

/-- All boxes that divide a large dilation fit the common upper bound.
Small dilations instead use the particular cell furnished by oneCover. -/
theorem selectOwner {I : Type} (A : Finset I) (H : I → ℕ)
    (Q δ K T : ℝ) (_q : 1 < Q) (_dp : 0 < δ)
    (smallCost : K*Q^(δ/4) ≤ T) (maxBox : ∀ j ∈ A, (H j:ℝ) ≤ T*Q^(1-δ))
    (r : ℕ) (small : (r:ℝ) ≤ Q^(1-δ) →
      ∃ j ∈ A, r ∣ H j ∧ (H j:ℝ) ≤ r*(K*Q^(δ/4))) (tp : 0 ≤ T) :
    (∃ j ∈ A, r ∣ H j ∧ (H j:ℝ) ≤ T*r) ∨
    ((∀ j ∈ A, ¬r ∣ H j) ∧ Q^(1-δ) < r) := by
  by_cases le : (r:ℝ) ≤ Q^(1-δ)
  · obtain ⟨j,hj,d,b⟩ := small le
    exact Or.inl ⟨j,hj,d,b.trans ((mul_le_mul_of_nonneg_left smallCost
      (Nat.cast_nonneg r)).trans_eq (mul_comm _ _))⟩
  by_cases some : ∃ j ∈ A, r ∣ H j
  · obtain ⟨j,hj,d⟩ := some
    exact Or.inl ⟨j,hj,d,(maxBox j hj).trans (mul_le_mul_of_nonneg_left (le_of_not_ge le) tp)⟩
  push Not at some
  exact Or.inr ⟨some,lt_of_not_ge le⟩

theorem singleTarget (S : Alphabet) (hs : PrimeSet S) (many : 2 ≤ S.card)
    (δ : ℝ) (dp : 0 < δ) :
    let m := δ/(4*S.card)
    ∃ J : ℕ, ∀ a : S →₀ ℕ, let Q : ℝ := index S a
      1 < Q →
      let A := windowBoxPositions S J (fun _ : Unit => a) δ m
      let H := windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m
      ∀ T : ℝ, 0 ≤ T →
      exp (∑ p : S, log p.val)*Q^(δ/4) ≤ T →
      (∀ j ∈ A, (H j:ℝ) ≤ T*Q^(1-δ)) →
      ∃ owner : ℕ → Option (WindowBoxTag S J Unit),
        ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S →
          match owner r with
          | some j => j ∈ A ∧ r ∣ H j ∧ (H j:ℝ) ≤ T*r
          | none => (∀ j ∈ A, ¬r ∣ H j) ∧ Q^(1-δ) < r := by
  intro m
  obtain ⟨J,cov⟩ := oneCover S hs many δ dp
  refine ⟨J,?_⟩
  intro a Q hq A H T tp sc mb
  have pick (r : ℕ) : ∃ z : Option (WindowBoxTag S J Unit), 0 < r → r.primeFactors ⊆ S →
      match z with
      | some j => j ∈ A ∧ r ∣ H j ∧ (H j:ℝ) ≤ T*r
      | none => (∀ j ∈ A, ¬r ∣ H j) ∧ Q^(1-δ) < r := by
    by_cases h : 0 < r ∧ r.primeFactors ⊆ S
    · rcases selectOwner A H Q δ _ T hq dp sc mb r ((cov a hq).2.2 r h.1 h.2).1 tp with
        ⟨j,hj,d,c⟩|out
      · exact ⟨some j,fun _ _ => ⟨hj,d,c⟩⟩
      · exact ⟨none,fun _ _ => out⟩
    exact ⟨none,fun p s => (h ⟨p,s⟩).elim⟩
  exact Classical.axiomOfChoice pick
end
end I4Descenso
