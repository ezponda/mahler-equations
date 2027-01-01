import WindowAllFibres
import WindowSeedSupport

/-! Read the retained box fibres as labelled summands of the original
filter and seed factors. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (d : CappedOuter e p positions small H P)

/-- Each group has one filter factor and the original occurrence
labels, including repeated dilates of the same seed. -/
def CappedOuter.fibreLabels (a : π) : Finset (Option d.inside) :=
  insert none ((univ.filter fun i => d.cover i = a).map ⟨some,Option.some_injective _⟩)

def CappedOuter.fibreFactor (a : π) : Option d.inside → Series
  | none => boxPolynomial (P a) (H a)
  | some i => V (dilateAt e p i.val) (seedAt e p i.val).series

def CappedOuter.fibreWeight (a : π) (l : Option d.inside →₀ ℕ) : K :=
  ∏ i ∈ d.fibreLabels a, PowerSeries.coeff (l i) (d.fibreFactor a i)

theorem CappedOuter.fibreRead (a : π) (ha : a ∈ positions) (n : ℕ) :
    (d.Q a).coeff n = ∑ l ∈ (d.fibreLabels a).finsuppAntidiag n, d.fibreWeight a l := by
  unfold CappedOuter.fibreWeight
  rw [← Polynomial.coeff_coe,d.grouped a ha,← PowerSeries.coeff_prod]
  congr 1
  rw [CappedOuter.fibreLabels,prod_insert (by simp),prod_map]
  rfl

/-- Expand every retained box coefficient back into its original
fibre. A term still carries the outer labels and all inside and
outside Taylor labels. Every kept fibre is expanded, including
ones whose signed sum vanishes. -/
theorem CappedOuter.coefficientByRawFibres (n : ℕ) :
    d.coefficient e n =
    letI : DecidableEq (copies m) := Classical.decEq _
    let F := positions.disjSum (univ \ d.inside)
    (∏ i : copies m, scalarAt e p i) *
      ∑ l ∈ F.finsuppAntidiag n with windowCapCondition positions H P l,
        (∑ q ∈ positions.pi (fun a => (d.fibreLabels a).finsuppAntidiag (l (.inl a))),
          ∏ a ∈ positions.attach, d.fibreWeight a.val (q a.val a.property)) *
        ∏ i ∈ univ \ d.inside,
          PowerSeries.coeff (l (.inr i)) (V (dilateAt e p i) (seedAt e p i).series) := by
  dsimp only [CappedOuter.coefficient]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [Finset.prod_disjSum]
  congr 1
  have box (a : π) (ha : a ∈ positions) :
      PowerSeries.coeff (l (.inl a))
        (windowFibreFactor d.Q (fun j => V (dilateAt e p j) (seedAt e p j).series) (.inl a)) =
        ∑ q ∈ (d.fibreLabels a).finsuppAntidiag (l (.inl a)), d.fibreWeight a q := by
    exact (Polynomial.coeff_coe _ _).trans (d.fibreRead a ha _)
  rw [prod_congr rfl box,Finset.prod_sum]
  apply sum_congr
  · ext q
    simp only [Finset.mem_pi,Finset.mem_finsuppAntidiag]
  · intro q _
    rfl

/-- The nonzero filter contribution at a box comes from a degree
in its actual polynomial support, including degree zero. -/
theorem CappedOuter.filterIndex (a : π) (Hp : 0 < H a) (l : Option d.inside →₀ ℕ)
    (nonzero : d.fibreWeight a l ≠ 0) :
    ∃ c ∈ (P a).support, l none = c*H a ∧
      PowerSeries.coeff (l none) (d.fibreFactor a none) = ((P a).coeff c : K) := by
  have n0 : PowerSeries.coeff (l none) (d.fibreFactor a none) ≠ 0 :=
    fun z => nonzero (prod_eq_zero (by simp [CappedOuter.fibreLabels]) z)
  have read : PowerSeries.coeff (l none) (d.fibreFactor a none) =
      if H a ∣ l none then ((P a).coeff (l none/H a) : K) else 0 := by
    change PowerSeries.coeff (l none) ((boxPolynomial (P a) (H a) : Polynomial K) : Series) = _
    rw [Polynomial.coeff_coe,boxPolynomial,Polynomial.coeff_expand Hp]
    split
    · rw [Polynomial.coeff_map]
      rfl
    · rfl
  have dvd : H a ∣ l none := by
    by_contra h
    exact n0 (by rw [read,if_neg h])
  rw [read,if_pos dvd] at n0
  refine ⟨l none/H a,Polynomial.mem_support_iff.mpr (fun z => n0 (by simp [z])),
    (Nat.div_mul_cancel dvd).symm,?_⟩
  rw [read,if_pos dvd]

/-- Every periodic occurrence retained at this position has a
positive seed index and exact Taylor degree. -/
theorem CappedOuter.seedIndex (a : π) (l : Option d.inside →₀ ℕ)
    (nonzero : d.fibreWeight a l ≠ 0) (i : d.inside) (hi : d.cover i = a) :
    ∃ t : ℕ, 0 < t ∧ l (some i) = t*dilateAt e p i.val ∧
      PowerSeries.coeff t (seedAt e p i.val).series ≠ 0 := by
  have hit : some i ∈ d.fibreLabels a := by simp [CappedOuter.fibreLabels,hi]
  have nz : PowerSeries.coeff (l (some i)) (d.fibreFactor a (some i)) ≠ 0 :=
    fun z => nonzero (prod_eq_zero hit z)
  have pos : 0 < dilateAt e p i.val :=
    Nat.mul_pos ((e i.val.val.1).smoothPositive (chooseTag e p i.val))
      ((e i.val.val.1).initialPositive (chooseTag e p i.val))
  obtain ⟨t,tp,eq,value,_,_⟩ :=
    (seedAt e p i.val).nonzeroDilatedDegree pos nz
  exact ⟨t,tp,eq,value⟩

end ArticleI.Manuscript.WindowRawArrays
