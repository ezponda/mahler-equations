import WindowSignedMonomial

/-! Assemble the coefficient identity of the complete polynomial
from the actual labelled monomials. Each summand uses the same
filter, including on the left of the mark. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable [Fact (∀ k : positions, 0 < H k.val)]

/-- Dropping zero outer operator products does not change the retained
coefficient. The resulting signed sum ranges over the actual terms. -/
theorem sum_actualWeight_read {m : (X ⊕ Y) →₀ ℕ} {N n : ℕ}
    (data : ∀ p : Outer e m N, CappedOuter e p positions small H P) :
    (∑ t : ActualWord data n, t.weight) =
      ∑ p : Outer e m N, (∏ i : copies m, scalarAt e p i) *
        ∑ a : OriginalIndices (data p) n, a.weight (data p) := by
  change (∑ t : Σ p : Outer e m N,
      {_a : OriginalIndices (data p) n // ∀ i, scalarAt e p i ≠ 0},
        (∏ i : copies m, scalarAt e t.1 i) * t.2.val.weight (data t.1)) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  let f (x : OriginalIndices (data p) n) :=
    (∏ i : copies m, scalarAt e p i) * x.weight (data p)
  have read : (∑ x : {_a : OriginalIndices (data p) n // ∀ i, scalarAt e p i ≠ 0}, f x.val) =
      ∑ x ∈ (univ : Finset (OriginalIndices (data p) n)).filter (fun _ => ∀ i, scalarAt e p i ≠ 0), f x :=
    (sum_subtype _ (fun x => mem_filter_univ x) f).symm
  change (∑ x : {_a : OriginalIndices (data p) n // ∀ i, scalarAt e p i ≠ 0}, f x.val) = _
  rw [read,Finset.sum_filter,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases nonzero : ∀ i, scalarAt e p i ≠ 0
  · rw [if_pos nonzero]
  · have zero : ∃ i, scalarAt e p i = 0 := by
      push Not at nonzero
      exact nonzero
    obtain ⟨i,z⟩ := zero
    rw [if_neg nonzero,prod_eq_zero (mem_univ i) z,zero_mul]

variable (s : SlotSpec I π positions) [Fintype I]

/-- The polar polynomial written as a sum over the actual original
monomials. A monomial with the wrong number of mixed occurrences has
no slot equivalence, so its contribution is zero. -/
def windowPolarPolynomial (P₀ : MvPolynomial (X ⊕ Y) ℚ) (N : ℕ) :
    MvPolynomial (X ⊕ Y) K :=
  ∑ m : P₀.support, (algebraMap ℚ K (P₀.coeff m.val) *
    polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s) • rayMonomial m.val

omit [Fact (∀ k : positions, 0 < H k.val)] in
theorem windowPolarPolynomial_read (P₀ : MvPolynomial (X ⊕ Y) ℚ) (N h : ℕ) :
    PowerSeries.coeff h (MvPolynomial.aeval g (windowPolarPolynomial (H := H) (P := P) e s P₀ N)) =
      ∑ m : P₀.support, (algebraMap ℚ K (P₀.coeff m.val) *
        polarizedMonomial (e := e) (m := m.val) (N := N) (H := H) (P := P) s) *
        PowerSeries.coeff h (MvPolynomial.aeval g (rayMonomial m.val)) := by
  simp [windowPolarPolynomial, smul_eq_mul]

/-- The nonnegative half of the signed window on the original
filtered polynomial. The geometric inputs concern individual
labelled terms and their placement, rather than a coefficient identity. -/
theorem filteredRightIdentity (P₀ : MvPolynomial (X ⊕ Y) ℚ) (N h : ℕ)
    (tail : h ≤ N)
    (data : ∀ m : P₀.support, ∀ p : Outer e m.val N, CappedOuter e p positions small H P)
    (read : let n := (∑ j, s.target j)+h
      PowerSeries.coeff n (filtered g P₀ (combinedWindowFilter positions H P)) =
        ∑ m : P₀.support, algebraMap ℚ K (P₀.coeff m.val) *
          ∑ p : Outer e m.val N, (∏ i : copies m.val, scalarAt e p i) *
            ∑ q : OriginalIndices (data m p) n, q.weight (data m p))
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d)
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (nearSmall : ∀ j k, s.near j k → k.val ∉ small)
    (size : ∀ k : positions, h ≤ H k.val*(P k.val).natDegree)
    (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (cover : ∀ (m : P₀.support)
      (a : RayWord (e := e) (m := m.val) (N := N) h)
      (j : RayCopy m.val), copySeed (rayLabel m.val j) (a.val j).1 ≠ .impulse →
        ∃ k ∈ positions ∩ small,
          (copySeed (rayLabel m.val j) (a.val j).1).conductor *
            copyDilation (rayLabel m.val j) (a.val j).1 ∣ H k)
    (slotSep : ∀ m : P₀.support,
      SlotDilationSeparates (e := e) (m := m.val) (N := N) (H := H) (P := P) s)
    (matching : ∀ m : P₀.support, ∀ t : ActualWord (data m) ((∑ j, s.target j)+h),
      Nonempty (t.Matching s)) :
    PowerSeries.coeff ((∑ j, s.target j)+h) (filtered g P₀ (combinedWindowFilter positions H P)) =
      (combinedWindowFilter positions H P).coeff 0 *
        PowerSeries.coeff h (MvPolynomial.aeval g (windowPolarPolynomial (H := H) (P := P) e s P₀ N)) := by
  rw [read,windowPolarPolynomial_read,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [← sum_actualWeight_read e (data m),sum_actualWeight s (data m) separate nearSmall size
    constant (fun a => cover m a.2) (slotSep m) (matching m),rayWordCoefficient e h tail shape]
  ring

set_option linter.style.haveILetI false in
/-- The negative-offset identity, using the same actual coefficient
formula and the exclusion of its retained terms. -/
theorem filteredLeftIdentity (P₀ : MvPolynomial (X ⊕ Y) ℚ) (N n : ℕ)
    (data : ∀ m : P₀.support, ∀ p : Outer e m.val N, CappedOuter e p positions small H P)
    (read : PowerSeries.coeff n (filtered g P₀ (combinedWindowFilter positions H P)) =
        ∑ m : P₀.support, algebraMap ℚ K (P₀.coeff m.val) *
          ∑ p : Outer e m.val N, (∏ i : copies m.val, scalarAt e p i) *
            ∑ q : OriginalIndices (data m p) n, q.weight (data m p))
    (exclude : ∀ m : P₀.support, IsEmpty (ActualWord (data m) n)) :
    PowerSeries.coeff n (filtered g P₀ (combinedWindowFilter positions H P)) = 0 := by
  rw [read]
  apply sum_eq_zero
  intro m _
  rw [← sum_actualWeight_read e (data m)]
  letI : IsEmpty (ActualWord (data m) n) := exclude m
  rw [Fintype.sum_empty,mul_zero]

end ArticleI.Manuscript.WindowRawArrays
