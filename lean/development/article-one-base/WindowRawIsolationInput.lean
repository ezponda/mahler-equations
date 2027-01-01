import WindowRawCosts
import WindowTupleGrid

/-! Give the isolation theorem the actual occurrence and filter data
read from a retained coefficient, including the signed balance. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}
variable {d : CappedOuter e p (windowBoxPositions S G a δ mesh)
    (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P}
variable {n : ℕ} (term : RetainedTerm d n)

/-- A retained coefficient directly supplies an occurrence of the
integral seed used in the arithmetic types. -/
def RetainedTerm.actualOccurrence (i : copies m)
    (cond : (seedAt e p i).conductor.primeFactors ⊆ S)
    (smooth : (dilateAt e p i).primeFactors ⊆ S) : WindowOccurrence S where
  label := seedAt e p i
  t := (term.seedIndex i).choose
  s := dilateAt e p i
  positive := (term.seedIndex i).choose_spec.1
  dilationPositive := Nat.mul_pos ((e i.val.1).smoothPositive (chooseTag e p i))
    ((e i.val.1).initialPositive (chooseTag e p i))
  smooth := smooth
  conductorSmooth := cond
  coefficient := (term.seedIndex i).choose_spec.2.2

@[simp] theorem RetainedTerm.actualOccurrence_degree (i : copies m)
    (cond : (seedAt e p i).conductor.primeFactors ⊆ S)
    (smooth : (dilateAt e p i).primeFactors ⊆ S) :
    (term.actualOccurrence i cond smooth).degree = term.seedDegree i :=
  (term.seedIndex i).choose_spec.2.1.symm

def RetainedTerm.filterIndexAt (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (k : WindowBoxTag S G I) : ℕ :=
  if hk : k ∈ windowBoxPositions S G a δ mesh then
    (term.shiftIndex ⟨k,hk⟩ (cover.positive k hk)).choose
  else 0

/-- There is one filter exponent per position. Its sign weight
remains the original coefficient at the recovered exponent. -/
def RetainedTerm.actualShiftData (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (N B : ℕ) (bounded : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (crt : ∀ (z : S) k, k ∈ windowBoxPositions S G a δ mesh →
      ∀ c ∈ (P k).support, c ≠ 0 →
        let H := windowBoxSize S a L δ mesh k
        c*(H/z.val^H.factorization z.val) ≡ 1 [MOD z.val^(N+1)]) :
    WindowShiftData a G L δ mesh N B where
  degree := term.filterIndexAt cover
  filter := P
  present := fun k pos => by
    by_contra miss
    exact pos.ne' (by simp [RetainedTerm.filterIndexAt,miss])
  support := fun k pos => by
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · unfold RetainedTerm.filterIndexAt
      rw [dif_pos hk]
      exact (term.shiftIndex ⟨k,hk⟩ (cover.positive k hk)).choose_spec.1
    · simp [RetainedTerm.filterIndexAt,hk] at pos
  bounded := fun k => by
    unfold RetainedTerm.filterIndexAt
    split
    next hk =>
      have seen := (term.shiftIndex ⟨k,hk⟩ (cover.positive k hk)).choose_spec.1
      exact (Polynomial.le_natDegree_of_mem_supp _ seen).trans (bounded k hk)
    next => exact Nat.zero_le _
  residues := crt

theorem RetainedTerm.actualShiftData_read (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (N B : ℕ) (bounded : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (crt : ∀ (z : S) k, k ∈ windowBoxPositions S G a δ mesh →
      ∀ c ∈ (P k).support, c ≠ 0 →
        let H := windowBoxSize S a L δ mesh k
        c*(H/z.val^H.factorization z.val) ≡ 1 [MOD z.val^(N+1)]) :
    (∑ k, (term.actualShiftData cover N B bounded crt).shift k) +
      (∑ i : copies m, term.seedDegree i) = n := by
  have read : (∑ k, (term.actualShiftData cover N B bounded crt).shift k) =
      ∑ k : (windowBoxPositions S G a δ mesh), term.shiftDegree k := by
    rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (WindowBoxTag S G I)))
      (p := fun k => k ∈ windowBoxPositions S G a δ mesh)]
    have eq : (univ : Finset (WindowBoxTag S G I)).filter
        (fun k => k ∈ windowBoxPositions S G a δ mesh) = windowBoxPositions S G a δ mesh := by
      ext k
      simp
    rw [eq]
    have zero : ∑ k ∈ univ.filter (fun k => k ∉ windowBoxPositions S G a δ mesh),
        (term.actualShiftData cover N B bounded crt).shift k = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [WindowShiftData.shift,RetainedTerm.actualShiftData,RetainedTerm.filterIndexAt,(mem_filter.mp hk).2]
    rw [zero,add_zero,← sum_attach (windowBoxPositions S G a δ mesh)]
    apply sum_congr (by ext k; simp)
    intro k _
    unfold WindowShiftData.shift RetainedTerm.actualShiftData RetainedTerm.filterIndexAt
    dsimp only
    rw [dif_pos k.property]
    exact (term.shiftIndex ⟨k,k.property⟩ (cover.positive k k.property)).choose_spec.2.symm
  rw [read,term.totalDegree]

/-- Partition the occurrence labels into the mixed and ray lists.
The signed arithmetic input is the original coefficient degree
identity cast to integers, valid also for a negative offset. -/
theorem RetainedTerm.actualSignedBalance {M Y : Type} [Fintype M] [Fintype Y]
    (labels : M ⊕ Y ≃ copies m) (x : I → ℕ) (h : ℤ)
    (degree : (n:ℤ) = ((∑ i, x i : ℕ):ℤ)+h)
    (f : WindowBoxTag S G I → ℕ)
    (raw : (∑ k, f k)+(∑ i : copies m, term.seedDegree i) = n) :
    let w : WindowDegrees I M (WindowBoxTag S G I) Y :=
      ⟨x,term.seedDegree ∘ labels ∘ Sum.inl,f,term.seedDegree ∘ labels ∘ Sum.inr,h⟩
    ∑ i ∈ w.active, w.signed i = 0 := by
  dsimp only
  rw [WindowDegrees.signed_sum]
  have eq : (∑ i : copies m, term.seedDegree i) =
      (∑ i : M, term.seedDegree (labels (.inl i))) + ∑ j : Y, term.seedDegree (labels (.inr j)) := by
    rw [← Equiv.sum_comp labels term.seedDegree,Fintype.sum_sum_type]
  rw [eq] at raw
  have int : ((∑ k, f k : ℕ):ℤ) + (∑ i : M, (term.seedDegree (labels (.inl i)) : ℤ)) +
      (∑ j : Y, (term.seedDegree (labels (.inr j)) : ℤ)) = n := by
    exact_mod_cast (add_assoc _ _ _).trans raw
  push_cast at degree
  dsimp only [Function.comp_apply]
  linarith

end ArticleI.Manuscript.WindowRawArrays
