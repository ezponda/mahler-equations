import Exact.Undo

/-! Clearing rational translations on the integer candidates. Every term
is cleared to the same power, including terms of lower tuple degree. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {ι : Type} {E : List ℤ} {D : Polynomial K} {N : ι → Polynomial K}
variable {d H L m : ℕ} {P : Form ι} {τ : ι → Series}

theorem clearTerm (f : ι → Series) (h0 : D.eval 0 ≠ 0)
    (hd : D.natDegree ≤ m) (hn : ∀ i, (N i).natDegree ≤ m)
    (frac : ∀ i, (D : Series) * τ i = (N i : Series))
    (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (p : SmallTerm E L d P) :
    ∃ Q : Form ι, Degrees (H+m*d) d Q ∧
      undo D N Q = intoField ι (inZ ι D ^ d * P) ∧
      aeval (formalInputs f (fun _ => 0)) Q =
        (D : Series)^d * aeval (formalInputs f τ) P := by
  induction p with
  | start d j c hj _ =>
    let A : Form ι := C (c:K)*X none^j
    refine ⟨inZ ι D ^ d * A,?_,?_,?_⟩
    · have h := (range _ hj).2
      have u : Degrees H 0 A := degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _)
        (degreesPow degreesZ j)) (by simp;omega) (by simp)
      exact degreesRaise (degreesMul (degreesPow (degreesRaise (degreesInZ D) hd le_rfl) d) u)
        (by omega) (by omega)
    · rw [map_mul,map_pow,undoInZ,map_mul,map_pow]
      simp [undo]
    · rw [map_mul,map_pow,seriesInZ]
      simp [A,formalInputs]
  | @step P d p i ih =>
    obtain ⟨Q,hq,e,h⟩ := ih
    refine ⟨Q*translatedX D N i,?_,?_,?_⟩
    · rw [Nat.mul_succ,← add_assoc]
      exact degreesMul hq (translatedDegrees hd hn i)
    · rw [map_mul,e,undoX N h0 i,← map_mul,pow_succ]
      congr 1
      ring
    · rw [map_mul,h,translatedX,map_add,map_mul,seriesInZ,seriesInZ,aeval_X,formalInputs,
        sub_zero,Polynomial.coe_neg,← frac i,map_mul,aeval_X,formalInputs,pow_succ]
      ring

theorem clearOffer (f : ι → Series) (h0 : D.eval 0 ≠ 0)
    (hd : D.natDegree ≤ m) (hn : ∀ i, (N i).natDegree ≤ m)
    (frac : ∀ i, (D : Series) * τ i = (N i : Series))
    (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) {l : ℕ} (p : Offer E L l d P) (ne : P ≠ 0) :
    ∃ Q : Form ι, Q ≠ 0 ∧ Degrees (H+m*d) d Q ∧
      aeval (formalInputs f (fun _ => 0)) Q =
        (D : Series)^d * aeval (formalInputs f τ) P := by
  obtain ⟨r,_,F,h,rfl⟩ := p
  choose Q b e a using fun i => clearTerm f h0 hd hn frac range (h i)
  refine ⟨∑ i, Q i,?_,degreesSum _ _ (fun i _ => b i),?_⟩
  · intro z
    have v := congrArg (undo D N) z
    rw [map_sum,map_zero] at v
    simp only [e,← map_sum,← Finset.mul_sum] at v
    rw [map_mul,map_pow] at v
    exact ne (intoFieldInjective ((mul_eq_zero.mp v).resolve_left
      (pow_ne_zero d (intoFieldUnit h0)) |>.trans (map_zero _).symm))
  · simp only [map_sum,a,Finset.mul_sum]
end ArticleI
