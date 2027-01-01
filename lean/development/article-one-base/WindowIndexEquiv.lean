import WindowOuterEquiv
import WindowRawLabelsBijection
import WindowSeedSupport

/-! Recover the original seed and filter exponents from their Taylor
degrees. Positivity of the dilation makes the read-back unique. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

theorem boxCoeffIndex (P : Polynomial ℤ) {s : ℕ} (pos : 0 < s) (n : ℕ) :
    (boxPolynomial P s).coeff n = if s ∣ n then (P.coeff (n/s) : K) else 0 := by
  rw [boxPolynomial, Polynomial.coeff_expand pos]
  split
  · rw [Polynomial.coeff_map]
    rfl
  · rfl

theorem boxCoeffMultiple (P : Polynomial ℤ) {s : ℕ} (sp : 0 < s) (t : ℕ) :
    (boxPolynomial P s).coeff (t*s) = (P.coeff t : K) := by
  rw [boxCoeffIndex P sp, if_pos (dvd_mul_left s t),Nat.mul_div_cancel _ sp]

theorem dilateAt_pos (i : copies m) : 0 < dilateAt e p i :=
  Nat.mul_pos ((e i.val.1).smoothPositive (chooseTag e p i))
    ((e i.val.1).initialPositive (chooseTag e p i))

/-- The arithmetic indices of one retained summand. In particular a
filter exponent at a labelled position is counted once. -/
structure OriginalIndices (n : ℕ) where
  seed : copies m → ℕ
  shift : positions → ℕ
  degree : (∑ a : positions, shift a * H a.val) +
    (∑ i : copies m, seed i * dilateAt e p i) = n
  cap : ∀ a : positions,
    shift a * H a.val + (∑ i : d.inside with d.cover i = a.val, seed i.val * dilateAt e p i.val) ≤
      H a.val*(P a.val).natDegree
  nonzeroBox : ∀ a : positions, (P a.val).coeff (shift a) ≠ 0
  nonzeroSeed : ∀ i, PowerSeries.coeff (seed i) (seedAt e p i).series ≠ 0

def OriginalIndices.weight {n : ℕ} (a : OriginalIndices d n) : K :=
  (∏ k : positions, ((P k.val).coeff (a.shift k) : K)) *
    ∏ j : copies m, PowerSeries.coeff (a.seed j) (seedAt e p j).series

def OriginalIndices.degrees {n : ℕ} (a : OriginalIndices d n) (pos : ∀ x : positions, 0 < H x.val) :
    OriginalDegrees d n where
  seed i := a.seed i * dilateAt e p i
  shift i := a.shift i * H i.val
  degree := a.degree
  cap := a.cap
  nonzeroBox j := by
    rw [boxCoeffMultiple _ (pos j)]
    exact_mod_cast a.nonzeroBox j
  nonzeroSeed i := by
    rw [coeffDilatedSeedMul _ (dilateAt_pos (e := e) (p := p) i)]
    exact a.nonzeroSeed i

theorem OriginalIndices.degrees_weight {n : ℕ} (a : OriginalIndices d n)
    (pos : ∀ x : positions, 0 < H x.val) :
    (a.degrees d pos).weight d = a.weight d := by
  unfold OriginalDegrees.weight OriginalIndices.weight
  congr 1
  · exact prod_congr rfl fun j _ => boxCoeffMultiple _ (pos j) _
  · exact prod_congr rfl fun i _ => coeffDilatedSeedMul _ (dilateAt_pos (e := e) (p := p) i)

def OriginalDegrees.indices {n : ℕ} (a : OriginalDegrees d n) (pos : ∀ x : positions, 0 < H x.val) :
    OriginalIndices d n := by
  let t (i : copies m) := a.seed i / dilateAt e p i
  let u (j : positions) := a.shift j / H j.val
  have td (i : copies m) : a.seed i = t i * dilateAt e p i := by
    obtain ⟨k,_,eq,_,_,_⟩ :=
      (seedAt e p i).nonzeroDilatedDegree (dilateAt_pos (e := e) (p := p) i) (a.nonzeroSeed i)
    unfold t
    rw [eq,Nat.mul_div_cancel _ (dilateAt_pos (e := e) (p := p) i)]
  have ud (j : positions) : a.shift j = u j * H j.val := by
    have div : H j.val ∣ a.shift j := by
      by_contra nd
      exact a.nonzeroBox j (by rw [boxCoeffIndex _ (pos j),if_neg nd])
    exact (Nat.div_mul_cancel div).symm
  refine ⟨t,u,?_,?_,?_,?_⟩
  · simpa only [← td,← ud] using a.degree
  · intro j
    simpa only [← td,← ud] using a.cap j
  · intro j z
    apply a.nonzeroBox j
    rw [ud j,boxCoeffMultiple _ (pos j),z,Int.cast_zero]
  · intro i z
    apply a.nonzeroSeed i
    rw [td i,coeffDilatedSeedMul _ (dilateAt_pos (e := e) (p := p) i),z]

private theorem index_ext {n : ℕ} {a b : OriginalIndices d n}
    (seed : a.seed = b.seed) (shift : a.shift = b.shift) : a = b := by
  cases a
  cases b
  cases seed
  cases shift
  rfl

private theorem degrees_ext {n : ℕ} {a b : OriginalDegrees d n}
    (seed : a.seed = b.seed) (shift : a.shift = b.shift) : a = b := by
  cases a
  cases b
  cases seed
  cases shift
  rfl

/-- Dilation and filter exponents are forced by the local degrees;
passing to them does not add witnesses or duplicate a term. -/
def indexEquiv (n : ℕ) (pos : ∀ x : positions, 0 < H x.val) :
    OriginalIndices d n ≃ OriginalDegrees d n where
  toFun a := a.degrees d pos
  invFun a := a.indices d pos
  left_inv a := by
    apply index_ext d <;> funext j
    · change _ * _ / _ = _
      exact Nat.mul_div_cancel _ (dilateAt_pos (e := e) (p := p) j)
    · change _ * _ / _ = _
      exact Nat.mul_div_cancel _ (pos j)
  right_inv a := by
    apply degrees_ext d <;> funext j
    · change a.seed j / dilateAt e p j * dilateAt e p j = a.seed j
      obtain ⟨k,_,eq,_,_,_⟩ :=
        (seedAt e p j).nonzeroDilatedDegree (dilateAt_pos (e := e) (p := p) j) (a.nonzeroSeed j)
      rw [eq,Nat.mul_div_cancel _ (dilateAt_pos (e := e) (p := p) j)]
    · change a.shift j / H j.val * H j.val = a.shift j
      apply Nat.div_mul_cancel
      by_contra h
      exact a.nonzeroBox j (by rw [boxCoeffIndex _ (pos j),if_neg h])

end ArticleI.Manuscript.WindowRawArrays
