import ArticleOne.I4ContactoAngleHeight
open ArticleI ArticleI.Manuscript Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Alphabet}

theorem separatedTerms (hs : PrimeSet S) (A : Matrix ι ι ℤ)
    (level : ι ↪ ℕ) (D : ι → ι → Expn S) (c : ι → ι → ℕ) {C : ℕ}
    (fact : ∀ i j, (A i j).natAbs = c i j*index S (D i j))
    (cp : ∀ i j, 0 < c i j) (cb : ∀ i j, c i j ≤ C)
    (w : ι → S → ℝ) (E : ℕ → ℝ) {Δ M B ν : ℝ} (pM : 1 ≤ M)
    (pE : ∀ i, 0 ≤ E i) (pB : 0 ≤ B)
    (rangeW : ∀ i p, 0 ≤ w i p ∧ w i p ≤ 1)
    (distinct : ∀ i j, i ≠ j → ∃ p, Δ ≤ |w i p-w j p|)
    (large : ∀ j ∈ Set.range level, 0 < j →
      (∑ k ∈ range j, E k)*log M + 2*Fintype.card ι*B +
        Fintype.card ι*log C+(ν+1)*log M < E j*log M*Δ)
    (approx : ∀ i k p, |(D i k p:ℝ)*log p.val-E (level i)*log M*w k p| ≤ B)
    (u v : Equiv.Perm ι) (ne : u ≠ v) :
    M^(ν+1) < (bandRatioHeight (signedTerm A u) (signedTerm A v):ℝ) := by
  have neq : (⇑u.symm : ι → ι) ≠ ⇑v.symm := by
    intro h
    apply ne
    exact congrArg Equiv.symm (Equiv.ext (congrFun h))
  obtain ⟨p,h⟩ := lastRow level u.symm v.symm neq w E (log_nonneg pM) pE pB rangeW distinct (margin := Fintype.card ι*log C+(ν+1)*log M)
    (fun j ⟨i,e,diff⟩ higher => by
      obtain ⟨k,hk⟩ := v.symm.surjective (u.symm i)
      have ki : k ≠ i := by rintro rfl; exact diff hk.symm
      have g : u.symm k ≠ v.symm k := by
        intro z
        exact ki (u.symm.injective (z.trans hk))
      have lt : level k < j := lt_of_le_of_ne (le_of_not_gt (fun b => g (higher k b)))
        (fun a => ki (level.injective (a.trans e.symm)))
      linarith [large j ⟨i,e⟩ (Nat.zero_le _ |>.trans_lt lt)])
    (fun i j p => (D i j p:ℝ)*log p.val) approx
  have h' := (exp_lt_exp.mpr h).trans_le (heightTerms hs A D c fact cp cb u v p)
  have pc : 0 < C := by
    cases isEmpty_or_nonempty ι with
    | inl empty => exact (ne (Subsingleton.elim _ _)).elim
    | inr non =>
      let i := Classical.choice non
      exact (cp i i).trans_le (cb i i)
  rw [exp_add,exp_nat_mul,exp_log (by positivity),mul_comm (ν+1),← rpow_def_of_pos (by linarith : 0 < M)] at h'
  exact lt_of_mul_lt_mul_left h' (by positivity)

/-- Finite initial segments inherit a choice with uniform strict slack at every later row. -/
noncomputable def exponents (Δ C : ℝ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ⌊(2*(∑ k : Fin (j+1), (exponents Δ C k:ℝ))+C)/Δ⌋₊+1
termination_by j => j
decreasing_by exact Nat.lt_succ_iff.mp k.isLt |>.trans_lt (Nat.lt_succ_self _)

theorem exponentGap {Δ C : ℝ} (p : 0 < Δ) (j : ℕ) :
    2*(∑ k : Fin (j+1), (exponents Δ C k:ℝ))+C < exponents Δ C (j+1)*Δ := by
  conv_rhs => rw [exponents]
  push_cast
  exact (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
