import WindowIndexEquiv
import WindowTermSum

/-! Read the coefficient by actual seed and filter exponents, with
finite occurrence labels already present in the series expansion. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}

instance CappedOuter.originalIndicesFintype (d : CappedOuter e p positions small H P)
    (n : ℕ) [h : Fact (∀ x : positions, 0 < H x.val)] : Fintype (OriginalIndices d n) :=
  Fintype.ofEquiv (OriginalDegrees d n) (indexEquiv d n h.out).symm

theorem CappedOuter.coefficientByOriginalIndices (d : CappedOuter e p positions small H P)
    (n : ℕ) [h : Fact (∀ x : positions, 0 < H x.val)] :
    d.coefficient e n = (∏ i : copies m, scalarAt e p i) *
      ∑ a : OriginalIndices d n, a.weight d := by
  rw [d.coefficientByOriginalDegrees]
  exact congrArg (fun c : K => (∏ i : copies m, scalarAt e p i) * c)
    (Fintype.sum_equiv (indexEquiv d n h.out).symm _ _ (by
      intro a
      rw [← OriginalIndices.degrees_weight d ((indexEquiv d n h.out).symm a) h.out]
      exact congrArg (fun u : OriginalDegrees d n => u.weight d)
        ((indexEquiv d n h.out).apply_symm_apply a).symm))

/-- The coefficient of the entire filtered test is a sum over
original labelled exponents and the finite outer label choices.
The degree cut is still respected on every assigned fibre. -/
theorem filteredCoefficientByOriginalIndices
    (e : ∀ j, WindowFactorExpansion (g j)) (P₀ : MvPolynomial J ℚ) (N D k₀ : ℕ)
    (positions small : Finset π) (H : π → ℕ) (filters : π → Polynomial ℤ)
    [h : Fact (∀ x : positions, 0 < H x.val)] (W : π → Polynomial K)
    (fact : ∀ j ∈ positions, (boxPolynomial (filters j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^(D*(k₀+1))*(W j : Series))
    (deg : ∀ j ∈ positions, D*(k₀+1)*H j+(W j).natDegree = H j*(filters j).natDegree)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d)
    (count : ∀ m ∈ P₀.support, (copies m).card ≤ D)
    (orders : ∀ m ∈ P₀.support, ∀ (p : Outer e m N) (i : copies m), (seedAt e p i).order ≤ k₀) :
    ∃ data : ∀ m : P₀.support, ∀ p : Outer e m.val N, CappedOuter e p positions small H filters,
    ∀ n ≤ N, PowerSeries.coeff n (filtered g P₀ (combinedWindowFilter positions H filters)) =
      ∑ m : P₀.support, algebraMap ℚ K (P₀.coeff m.val) *
        ∑ p : Outer e m.val N, (∏ i : copies m.val, scalarAt e p i) *
          ∑ a : OriginalIndices (data m p) n, a.weight (data m p) := by
  obtain ⟨data,read⟩ := coefficientByAllCappedFibres e P₀ N D k₀ positions small H
    (fun j hj => h.out ⟨j,hj⟩) filters W fact deg shape count orders
  refine ⟨data,fun n hn => ?_⟩
  rw [read n hn]
  simp_rw [CappedOuter.coefficientByOriginalIndices]

end ArticleI.Manuscript.WindowRawArrays
