import WindowRawArrays

/-! Move the fixed operator and seed labels outside Taylor convolution
on the entire prefix used by the window. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset
open LabelledCoefficients
variable {J : Type} {g : J → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))

/-- The series for a fixed choice at one occurrence, before reading
any Taylor degree. -/
def componentSeries (W : Polynomial K) (m : J →₀ ℕ) :
    (i : Option (Σ j : J, Fin (m j))) → Tag e m i → Series
  | none, _ => (W : Series)
  | some i, t => (e i.1).scalar t •
      V ((e i.1).smooth t*(e i.1).initial t) ((e i.1).seed t).series

theorem componentSeries_read (W : Polynomial K) (m : J →₀ ℕ)
    (i : Option (Σ j : J, Fin (m j))) (t : Tag e m i) (n : ℕ) :
    PowerSeries.coeff n (componentSeries e W m i t) = weight e W m i n t := by
  cases i with
  | none => exact Polynomial.coeff_coe W n
  | some i =>
    change PowerSeries.coeff n ((e i.1).scalar t • _) = _
    rw [map_smul,smul_eq_mul]
    rfl

/-- Extending each term list to the full window cutoff does not change
the coefficient. The exact support condition of the lists uses only
the smooth index. A fixed initial dilation can only increase the
least possible positive Taylor degree. -/
theorem weightAtCutoff {f : Series} (e : WindowFactorExpansion f)
    (shape : ∀ d t, t ∈ e.terms d ↔ e.smooth t ≤ d)
    {n N : ℕ} (bound : n ≤ N) :
    PowerSeries.coeff n f = ∑ t ∈ e.terms N, e.weight n t := by
  rw [e.read n]
  apply sum_subset (fun t ht => (shape N t).mpr (((shape n t).mp ht).trans bound))
  intro t _ notMem
  have large : n < e.smooth t := by
    exact lt_of_not_ge (fun h => notMem ((shape n t).mpr h))
  unfold V
  rw [PowerSeries.coeff_mk]
  by_cases zero : n = 0
  · rw [zero,Nat.zero_div,PowerSeries.coeff_zero_eq_constantCoeff_apply,(e.seed t).allowed.1]
    simp
  · have no : ¬ e.smooth t*e.initial t ∣ n := fun h =>
      (large.trans_le (Nat.le_mul_of_pos_right _ (e.initialPositive t))).not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) h)
    simp [no]

/-- At every degree below the same cutoff, the outer sum has one term
per choice of monomial, occurrence and dilation/seed label. Each term
is the Taylor coefficient of the entire product for that fixed choice.
This is before choosing interior assignments or using isolation. -/
theorem coefficientByOuterLabels (P : MvPolynomial J ℚ) (W : Polynomial K)
    (n N : ℕ) (bound : n ≤ N)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d) :
    PowerSeries.coeff n (filtered g P W) =
      ∑ m ∈ P.support,
        algebraMap ℚ K (P.coeff m) *
          ∑ p ∈ (filterCopies m).pi (fun i => terms e m i N),
            PowerSeries.coeff n
              (∏ i ∈ (filterCopies m).attach, componentSeries e W m i.val (p i.val i.property)) := by
  rw [filteredCoefficient]
  apply sum_congr rfl
  intro m _
  congr 1
  have eq (l : _ →₀ ℕ) (hl : l ∈ (filterCopies m).finsuppAntidiag n) :
      ∏ i ∈ filterCopies m, PowerSeries.coeff (l i) (factors g W m i) =
        ∑ p ∈ (filterCopies m).pi (fun i => terms e m i N),
          ∏ i ∈ (filterCopies m).attach, weight e W m i.val (l i.val) (p i.val i.property) := by
    have readAt (i : Option (Σ j : J, Fin (m j))) (hi : i ∈ filterCopies m) :
        PowerSeries.coeff (l i) (factors g W m i) =
          ∑ t ∈ terms e m i N, weight e W m i (l i) t := by
      have low : l i ≤ n := (single_le_sum (fun j _ => Nat.zero_le (l j)) hi).trans_eq
        (mem_finsuppAntidiag.mp hl).1
      cases i with
      | none =>
        change PowerSeries.coeff (l none) (W : Series) = ∑ _t ∈ ({()} : Finset Unit), W.coeff (l none)
        rw [Polynomial.coeff_coe,Finset.sum_singleton]
      | some i => exact weightAtCutoff (e i.1) (shape i.1) (low.trans bound)
    rw [prod_congr rfl readAt,Finset.prod_sum]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro p _
  let f (i : Option (Σ j : J, Fin (m j))) :=
    if hi : i ∈ filterCopies m then componentSeries e W m i (p i hi) else 0
  have ff : (∏ i ∈ (filterCopies m).attach, componentSeries e W m i.val (p i.val i.property)) =
      ∏ i ∈ filterCopies m, f i := by
    rw [← prod_attach (filterCopies m) f]
    apply prod_congr rfl
    intro i _
    simp [f,i.property]
  rw [ff,PowerSeries.coeff_prod]
  apply sum_congr rfl
  intro l _
  rw [← prod_attach (filterCopies m) (fun i => PowerSeries.coeff (l i) (f i))]
  apply prod_congr rfl
  intro i _
  rw [show f i.val = componentSeries e W m i.val (p i.val i.property) by simp [f,i.property],
    componentSeries_read]

/-- The actual mixed atoms and the actual ray list admit one family of
cutoff expansions. In particular the universal shape condition of
`coefficientByOuterLabels` is discharged for both parts of the list. -/
theorem mixedAndRayCutoffData {S : Alphabet} (hs : PrimeSet S) {X Y : Type}
    (x : X → Series) (y : Y → Series)
    (B : X → RowRing S) (label : X → IntegralSeedLabel)
    (read : ∀ i, operateRow hs (B i) (label i).series = x i)
    (zy : ∀ j, PowerSeries.constantCoeff (y j) = 0)
    (ray : ∀ j, rayEquation (y j)) :
    ∃ (e : ∀ j : X ⊕ Y, WindowFactorExpansion (Sum.elim x y j)) (q : Y → ℕ),
      (∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n) ∧
      (∀ j, 2 ≤ q j) ∧
      ∀ j (t : (e (Sum.inr j)).Tag), (e (Sum.inr j)).scalar t ≠ 0 →
        ∃ k : ℕ, (e (Sum.inr j)).smooth t = q j^k := by
  choose p q qp ps power using fun j => rayFactorExpansion (zy j) (ray j)
  let m (i : X) : WindowFactorExpansion (x i) :=
    read i ▸ mixedFactorExpansion hs (B i) (label i)
  have transport {f g : Series} (agree : f = g) (a : WindowFactorExpansion f)
      (shape : ∀ n t, t ∈ a.terms n ↔ a.smooth t ≤ n) :
      ∀ n t, t ∈ (agree ▸ a : WindowFactorExpansion g).terms n ↔
        (agree ▸ a : WindowFactorExpansion g).smooth t ≤ n := by
    subst g
    exact shape
  have shape (i : X) : ∀ n t, t ∈ (m i).terms n ↔ (m i).smooth t ≤ n :=
    transport (read i) (mixedFactorExpansion hs (B i) (label i))
      (mixedFactorExpansion_shape hs (B i) (label i))
  let e (j : X ⊕ Y) : WindowFactorExpansion (Sum.elim x y j) :=
    match j with
    | .inl i => m i
    | .inr j => p j
  refine ⟨e,q,?_,qp,power⟩
  rintro (i|j)
  · exact shape i
  · exact ps j

end ArticleI.Manuscript.WindowRawArrays
