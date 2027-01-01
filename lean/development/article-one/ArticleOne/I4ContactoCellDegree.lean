import ArticleOne.I4ContactoPrepare
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {E : List ℤ} {N d : ℕ}

lemma termDegree {P : Form I} {m : ℕ} (h : SmallTerm E m d P) (α : K) (v : I → K) :
    (bind₁ (specialInputs α v) P).totalDegree ≤ d := by
  induction h with
  | start d j c hj size =>
    rw [map_mul,map_pow,bind₁_C_right,bind₁_X_right,specialInputs,← map_pow,← map_mul]
    rw [totalDegree_C]; exact Nat.zero_le _
  | step h i ih =>
    rw [map_mul,bind₁_X_right,specialInputs]
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add ih
    exact (totalDegree_sub _ _).trans (by simp)

theorem columnDegree (s : Cells I E N d) (i : Fin N) (Q α : K) (v : I → K) :
    (s.image Q α v (Pi.single i 1)).totalDegree ≤ d := by
  have e : s.poly (Pi.single i 1) = candidateTerm (s.ν i) (s.j i) 1 := by
    rw [Cells.poly,sum_eq_single i,Pi.single_eq_same]
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne,candidateTerm]
    simp
  change (C Q * bind₁ _ (s.poly _)).totalDegree ≤ d
  rw [e]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact termDegree (smallCell _ _ _ (s.mem i) (L:=0) (by simp) (s.deg i)) α v
