import WindowRegularRead

/-! A bounded exponent at each near prime encodes the whole shift.
Its support is independent of the chosen unit class and multiplier. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh : ℝ} {P : WindowBoxTag S G I → Polynomial ℤ}
variable (j : I) (d : S → ℕ)

def nearDegree (k : WindowBoxTag S G I) : ℕ :=
  match k with
  | .inl _ => 0
  | .inr (i,p) => if i = j then d p else 0

omit [Fintype I] in
@[simp] theorem nearDegree_on (p : S) :
    nearDegree (G := G) j d (windowNearEmbedding S G j p) = d p := by
  change (if j = j then d p else 0) = d p
  rw [if_pos rfl]

omit [Fintype I] in
theorem nearDegree_eq_zero_of_not_owned (k : WindowBoxTag S G I)
    (no : ¬ ∃ p, k = windowNearEmbedding S G j p) :
    nearDegree j d k = 0 := by
  cases k with
  | inl c => rfl
  | inr i =>
    obtain ⟨i,p⟩ := i
    have ne : i ≠ j := fun eq => no ⟨p,by subst i; rfl⟩
    simp [nearDegree,ne]

theorem nearDegree_positions
    (present : ∀ p : S, d p ≠ 0 → 0 < a j p) :
    (windowBoxPositions S G a δ mesh).filter (fun k => nearDegree j d k ≠ 0) =
      (univ.filter (fun p : S => d p ≠ 0)).map (windowNearEmbedding S G j) := by
  ext k
  constructor
  · intro h
    obtain ⟨_,nz⟩ := mem_filter.mp h
    obtain ⟨p,hp⟩ : ∃ p : S, k = windowNearEmbedding S G j p :=
      by_contra fun no => nz (nearDegree_eq_zero_of_not_owned j d k no)
    rw [hp,nearDegree_on] at nz
    exact mem_map.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,nz⟩,hp.symm⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    have nz := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨by
      change Sum.inr (j,p) ∈ windowBoxPositions S G a δ mesh
      rw [windowBoxPositions]
      exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,present p nz⟩),
      by simpa only [nearDegree_on] using nz⟩

theorem nearDegree_sum (present : ∀ p : S, d p ≠ 0 → 0 < a j p) :
    (∑ k : windowBoxPositions S G a δ mesh,
      nearDegree j d k.val*windowBoxSize S a L δ mesh k.val) =
      ∑ p ∈ univ.filter (fun p : S => d p ≠ 0), d p*nearWindowBox S (a j) p (windowPadding S L δ) := by
  let H := windowBoxSize (J := G) S a L δ mesh
  let D := nearDegree (G := G) j d
  let positions := windowBoxPositions S G a δ mesh
  have restrict :
      (∑ k : positions, D k.val * H k.val) =
        ∑ k ∈ positions.filter (fun k => D k ≠ 0), D k*H k := by
    calc
      _ = ∑ k ∈ positions, D k*H k := sum_attach positions _
      _ = _ := by
        symm
        apply sum_subset (filter_subset _ _)
        intro k hk h
        have zero : D k = 0 := by
          by_contra z
          exact h (mem_filter.mpr ⟨hk,z⟩)
        rw [zero,zero_mul]
  rw [restrict,nearDegree_positions j d present,sum_map]
  apply sum_congr rfl
  intro p _
  simp only [D,nearDegree_on]
  rfl

theorem nearDegree_prod (present : ∀ p : S, d p ≠ 0 → 0 < a j p)
    (constant : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).coeff 0 ≠ 0) :
    (∏ k : windowBoxPositions S G a δ mesh,
      ((P k.val).coeff (nearDegree j d k.val):K)/((P k.val).coeff 0:K)) =
      ∏ p ∈ univ.filter (fun p : S => d p ≠ 0),
        ((P (windowNearEmbedding S G j p)).coeff (d p):K) /
          ((P (windowNearEmbedding S G j p)).coeff 0:K) := by
  let D := nearDegree (G := G) j d
  let positions := windowBoxPositions S G a δ mesh
  have restrict : (∏ k : positions, ((P k.val).coeff (D k.val):K)/((P k.val).coeff 0:K)) =
      ∏ k ∈ positions.filter (fun k => D k ≠ 0), ((P k).coeff (D k):K)/((P k).coeff 0:K) := by
    calc
      _ = ∏ k ∈ positions, ((P k).coeff (D k):K)/((P k).coeff 0:K) := prod_attach positions _
      _ = _ := by
        symm
        apply prod_subset (filter_subset _ _)
        intro k hk h
        have zero : D k = 0 := by
          by_contra z
          exact h (mem_filter.mpr ⟨hk,z⟩)
        rw [zero,div_self (by exact_mod_cast constant k hk)]
  rw [restrict,nearDegree_positions j d present,prod_map]
  simp only [D,nearDegree_on]

end ArticleI.Manuscript.WindowRawArrays
