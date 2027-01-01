import ArticleOne.I4DescensoTransfer
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I]
  {D X J Q budget d e B C : ℕ} {ρ δ m : ℝ}

theorem absorbCost (X D B H W L C : ℕ) :
    W*(C*(L*((X+1)*((X+2)^H*((X+1)*(X+2)^B)^D)))) ≤
      C*(X+2)^(W+(L+(1+(H+(1+B)*D)))) := by
  calc
    _ ≤ (X+2)^W*(C*((X+2)^L*((X+2)*((X+2)^H*((X+2)*(X+2)^B)^D)))) :=
      Nat.mul_le_mul (absorbNat _ _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (absorbNat _ _)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)))))
    _ = _ := by simp only [pow_add,pow_one,pow_mul]; ring

theorem uniformCost (cat : Catalogue S budget (boxes S J)) (A : Data S I) {p : ℕ}
    (h : A.WeightBound p) (D : ℕ) :
    ∃ K : ℕ, ∀ X : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (X+2)^K ∧
      ∀ (Q : ℕ) (_ : 0 < Q) (M : Mesh S J Q δ ρ m) (P : MP I) (e C : ℕ),
      PolyCost e C P → P.totalDegree ≤ D →
      (∀ x ≤ X, PolyCost (e*d) (C*(X+2)^K) (Tx x (M.filterSide cat true) (M.plus A.columns) P)) ∧
      Through X (e*d) (C*(X+2)^K) ((M.filterSide cat true*M.filterSide cat false) *
        MvPolynomial.aeval (input A.columns) P) ∧
      Through X (e*d) (C*(X+2)^K) (PowerSeries.C (coeff 0 (M.filterSide cat false)) *
        MvPolynomial.aeval (input A.columns) P) := by
  obtain ⟨B,read⟩ := pieces A h
  let W := (D+1)^Fintype.card I
  let L := 2^D
  let H := (1+cat.mass)*boxes S J
  let H' := 1+(H+H)
  let K := W+(L+(1+(H'+(1+B)*D)))
  refine ⟨K,?_⟩
  intro X
  obtain ⟨d,pos,le,piecesX⟩ := read X
  have dk : B*D ≤ K := by
    have := Nat.mul_le_mul_right D (show B ≤ 1+B by omega)
    exact this.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))))
  refine ⟨d^D,by positivity,(Nat.pow_le_pow_left le D).trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) dk),?_⟩
  intro Q qp M P e C pc deg
  have plus := filterCost cat M qp true X
  have minus := filterCost cat M qp false X
  have enlarge (Y : PS) (cost : Through X 1 ((X+2)^H) Y) : Through X 1 ((X+2)^H') Y :=
    fun n hn => (cost n hn).weaken (Nat.pow_le_pow_right (by omega) (by unfold H'; omega))
  have both : Through X 1 ((X+2)^H') (M.filterSide cat true*M.filterSide cat false) := by
    intro n hn
    apply ((plus.mul minus) n hn).weaken
    unfold H'
    rw [pow_add,pow_one,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have const : Through X 1 ((X+2)^H') (PowerSeries.C (coeff 0 (M.filterSide cat false))) := by
    intro n hn
    rw [coeff_C]
    split
    · exact enlarge _ minus _ (Nat.zero_le _)
    exact .zero _ _
  have estimate := absorbCost X D B H' W L C
  have smaller : W*(C*((X+1)*((X+2)^H'*((X+1)*(X+2)^B)^D))) ≤ C*(X+2)^K :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
      (show 0 < L by unfold L; positivity)))) estimate
  refine ⟨fun x hx a => (txCost (enlarge _ plus) (piecesX.plus M) le pc deg hx a).weaken estimate,
    fun n hn => (evalCost both piecesX.full le pc deg n hn).weaken smaller,
    fun n hn => (evalCost const piecesX.full le pc deg n hn).weaken smaller⟩
end
end I4Descenso
