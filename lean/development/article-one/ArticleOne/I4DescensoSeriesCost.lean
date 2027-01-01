import ArticleOne.I4DescensoWeights
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {d X B J Q budget : ℕ} {ρ δ m : ℝ}

def Pieces (A : Data S I) (X d B : ℕ) :=
  ∀ (i : I) (n : ℕ), n ≤ X → ∀ T ⊆ Plan.allowed S n,
    Cost d B (∑ s ∈ T, coeff n (inputSeed A.columns i s))

theorem pieces {p : ℕ} [Fintype I] (A : Data S I) (h : A.WeightBound p) :
    ∃ C : ℕ, ∀ X : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (X+2)^C ∧ Pieces A X d ((X+2)^C) := by
  obtain ⟨K,b⟩ := A.seedBound
  refine ⟨1+(p+p+K),?_⟩
  intro X
  obtain ⟨d,pos,le,read⟩ := A.clearWeights h X
  refine ⟨d,pos,le.trans (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  intro i n hn T sub
  have incl : Plan.allowed S n ⊆ Plan.allowed S X :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hn))
  have card : T.card ≤ X+2 :=
    (card_le_card ((sub.trans incl).trans (filter_subset _ _))).trans (by rw [card_range]; omega)
  rw [pow_add,pow_one,pow_add]
  exact (Cost.sum T _ (fun s hs => b X d _ i s n hn (read i s (incl (sub hs))))).weaken
    (Nat.mul_le_mul_right _ card)

variable {A : Data S I}

theorem Pieces.full (h : Pieces A X d B) (i : I) : Through X d B (input A.columns i) := by
  intro n hn
  rw [input,coeff_mk]
  exact h i n hn _ Subset.rfl

theorem Pieces.plus (h : Pieces A X d B) (M : Mesh S J Q δ ρ m) (i : I) :
    Through X d B (M.plus A.columns i) := by
  intro n hn
  rw [Mesh.plus,coeff_mk]
  exact h i n hn _ (filter_subset _ _)

theorem Pieces.minus (h : Pieces A X d B) (M : Mesh S J Q δ ρ m) (i : I) :
    Through X d B (input A.columns i - M.plus A.columns i) := by
  intro n hn
  rw [map_sub,input,Mesh.plus,coeff_mk,coeff_mk]
  have sub := filter_subset (M.pos A.columns i) (Plan.allowed S n)
  rw [← sum_sdiff_eq_sub sub]
  exact h i n hn _ sdiff_subset

theorem filterCost (cat : Catalogue S budget (boxes S J)) (M : Mesh S J Q δ ρ m)
    (qp : 0 < Q) (b : Bool) (X : ℕ) :
    Through X 1 ((X+2)^((1+cat.mass)*boxes S J)) (M.filterSide cat b) := by
  let T := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = b)
  have sub : T ⊆ M.A := filter_subset _ _
  have bound (j) (hj : j ∈ T) : Through X 1 cat.mass (W (cat.P (M.H j)) (M.H j)) := by
    have hp : 0 < M.H j := by
      exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (sub hj)))
    intro n _
    rw [W,coeff_mk]
    split
    · apply Cost.int
      by_cases z : (cat.P (M.H j)).coeff (n/M.H j) = 0
      · simp [z]
      exact (single_le_sum (f := fun e => ((cat.P (M.H j)).coeff e).natAbs)
        (fun _ _ => Nat.zero_le _) (Polynomial.mem_support_iff.mpr z)).trans (cat.good _ hp).2.2.1
    exact .zero _ _
  have v := Through.prod T _ bound
  rw [one_pow] at v
  intro n hn
  apply (v n hn).weaken
  rw [pow_mul]
  apply (Nat.pow_le_pow_left (show (X+1)*cat.mass ≤ (X+2)^(1+cat.mass) by
    rw [pow_add,pow_one]; exact Nat.mul_le_mul (by omega) (absorbNat _ _)) _).trans
  exact Nat.pow_le_pow_right (by positivity) ((card_le_card sub).trans M.bound)
end
end I4Descenso
