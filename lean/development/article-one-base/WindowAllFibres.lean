import WindowCappedConvolution

/-! Apply the same fixed filter to every labelled monomial and every
outer dilation/seed tuple, simultaneously on the coefficient prefix. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
set_option maxHeartbeats 1000000
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))

abbrev Outer (m : J →₀ ℕ) (N : ℕ) :=
  ((filterCopies m).pi (fun i => terms e m i N) :
    Finset (∀ i ∈ filterCopies m, Tag e m i))

def chooseTag {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N) (i : copies m) : (e i.val.1).Tag :=
  p.val (.some i.val) (by simp [filterCopies,i.property])

def seedAt {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N) (i : copies m) : IntegralSeedLabel :=
  (e i.val.1).seed (chooseTag e p i)

def dilateAt {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N) (i : copies m) : ℕ :=
  (e i.val.1).smooth (chooseTag e p i)*(e i.val.1).initial (chooseTag e p i)

def scalarAt {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N) (i : copies m) : K :=
  (e i.val.1).scalar (chooseTag e p i)

theorem outerProduct (W : Polynomial K) {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N) :
    (∏ i ∈ (filterCopies m).attach, componentSeries e W m i.val (p.val i.val i.property)) =
      (W : Series) * ∏ i : copies m, scalarAt e p i • V (dilateAt e p i) (seedAt e p i).series := by
  let f (i : Option (Σ j : J, Fin (m j))) :=
    if hi : i ∈ filterCopies m then componentSeries e W m i (p.val i hi) else 0
  have eq : (∏ i ∈ (filterCopies m).attach, componentSeries e W m i.val (p.val i.val i.property)) =
      ∏ i ∈ filterCopies m, f i := by
    rw [← prod_attach (filterCopies m) f]
    apply prod_congr rfl
    intro i _
    simp [f,i.property]
  rw [eq,filterCopies,prod_insert (by simp),prod_map]
  have zero : f none = (W : Series) := by simp [f,filterCopies,componentSeries]
  rw [zero,← prod_attach]
  congr 1
  apply prod_congr (by ext i; simp)
  intro i _
  have mem : some i.val ∈ filterCopies m := by simp [filterCopies,i.property]
  change f (some i.val) = _
  rw [show f (some i.val) = componentSeries e W m (some i.val) (p.val _ mem) by simp [f,mem]]
  rfl

/-- After fixing a tuple of outer labels, the assignment uses a least
small box whenever one covers the occurrence. The grouped polynomial
and its degree cap belong to the same assignment. -/
structure CappedOuter {m : J →₀ ℕ} {N : ℕ} (p : Outer e m N)
    (positions small : Finset π) (H : π → ℕ) (P : π → Polynomial ℤ) where
  inside : Finset (copies m)
  cover : inside → π
  Q : π → Polynomial K
  read : ∀ i, i ∈ inside ↔ seedAt e p i ≠ .impulse ∧
    ∃ j ∈ positions, (seedAt e p i).conductor*dilateAt e p i ∣ H j
  valid : ∀ i, cover i ∈ positions ∧
    (seedAt e p i.val).conductor*dilateAt e p i.val ∣ H (cover i)
  prefer : ∀ i : inside, (∃ j ∈ positions ∩ small,
    (seedAt e p i.val).conductor*dilateAt e p i.val ∣ H j) → cover i ∈ small
  least : ∀ i : inside, ∀ j ∈ positions ∩ small,
    (seedAt e p i.val).conductor*dilateAt e p i.val ∣ H j → H (cover i) ≤ H j
  grouped : ∀ a ∈ positions, (Q a : Series) =
    (boxPolynomial (P a) (H a) : Series) *
      ∏ i : inside with cover i = a, V (dilateAt e p i.val) (seedAt e p i.val).series
  bounded : ∀ a ∈ positions, (Q a).natDegree ≤ H a*(P a).natDegree

def CappedOuter.coefficient {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
    {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
    (data : CappedOuter e p positions small H P) (n : ℕ) : K := by
  letI : DecidableEq (copies m) := Classical.decEq _
  let F := positions.disjSum (univ \ data.inside)
  exact (∏ i : copies m, scalarAt e p i) *
    ∑ l ∈ F.finsuppAntidiag n with windowCapCondition positions H P l,
      ∏ i ∈ F, PowerSeries.coeff (l i)
        (windowFibreFactor data.Q (fun j => V (dilateAt e p j) (seedAt e p j).series) i)

/-- The retained grouped sum is equal to the original coefficient for
the whole prefix. In particular there is one choice of assignment for
each outer label tuple, independent of the output degree. -/
theorem coefficientByAllCappedFibres (P : MvPolynomial J ℚ) (N D k₀ : ℕ)
    (positions small : Finset π) (H : π → ℕ) (positive : ∀ j ∈ positions, 0 < H j)
    (filters : π → Polynomial ℤ) (W : π → Polynomial K)
    (fact : ∀ j ∈ positions, (boxPolynomial (filters j) (H j) : Series) =
      (1-PowerSeries.X^(H j))^(D*(k₀+1))*(W j : Series))
    (deg : ∀ j ∈ positions, D*(k₀+1)*H j+(W j).natDegree = H j*(filters j).natDegree)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d)
    (count : ∀ m ∈ P.support, (copies m).card ≤ D)
    (orders : ∀ m ∈ P.support, ∀ (p : Outer e m N) (i : copies m), (seedAt e p i).order ≤ k₀) :
    ∃ data : ∀ m : P.support, ∀ p : Outer e m.val N, CappedOuter e p positions small H filters,
    ∀ n ≤ N, PowerSeries.coeff n (filtered g P (combinedWindowFilter positions H filters)) =
      ∑ m : P.support, algebraMap ℚ K (P.coeff m.val) *
        ∑ p : Outer e m.val N, (data m p).coefficient e n := by
  let A := combinedWindowFilter positions H filters
  have localChoice (m : P.support) (p : Outer e m.val N) :
      ∃ data : CappedOuter e p positions small H filters, ∀ n,
        PowerSeries.coeff n
          (∏ i ∈ (filterCopies m.val).attach, componentSeries e A m.val i.val (p.val i.val i.property)) =
          data.coefficient e n := by
    have card : (univ : Finset (copies m.val)).card ≤ D := by simpa using count m.val m.property
    have pos (i : copies m.val) : 0 < dilateAt e p i :=
      Nat.mul_pos ((e i.val.1).smoothPositive (chooseTag e p i))
        ((e i.val.1).initialPositive (chooseTag e p i))
    obtain ⟨inside,cover,Q,read,valid,prefer,least,grouped,bounded,value⟩ :=
      windowCappedConvolution (univ : Finset (copies m.val)) positions small H positive
        (seedAt e p) (dilateAt e p) (scalarAt e p) D k₀ card
        (fun i _ => orders m.val m.property p i) (fun i _ => pos i) filters W fact deg
    refine ⟨⟨inside,cover,Q,(fun i => by simpa using read i),valid,prefer,least,grouped,bounded⟩,?_⟩
    intro n
    rw [outerProduct e A p]
    simpa only [CappedOuter.coefficient,A] using value n
  choose data eq using localChoice
  refine ⟨data,fun n le => ?_⟩
  rw [coefficientByOuterLabels e P A n N le shape]
  rw [← sum_attach P.support]
  apply sum_congr (by ext m; simp)
  intro m _
  congr 1
  rw [← sum_attach ((filterCopies m.val).pi (fun i => terms e m.val i N))]
  apply sum_congr (by ext p; simp)
  intro p _
  exact eq m p n

end ArticleI.Manuscript.WindowRawArrays
