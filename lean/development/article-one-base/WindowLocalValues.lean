import WindowOperatorRow
import WindowGridProjection

/-! The value of one mixed row is an explicit function of its own
multiplier. The cutoff and the other multiplier coordinates have
disappeared from this formula. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L ρ δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} (P : WindowBoxTag S G I → Polynomial ℤ)

/-- Actual signed row values. For regular rows the empty shift is
included once. Nonempty shifts retain the sign of the fixed filter. -/
def localWindowValue (a : I → S →₀ ℕ) (L δ : ℝ) (B : ℕ) (regular : Finset I)
    (j : I) (l : IntegralSeedLabel) (R : RowRing S) (u : ℕ) : K :=
  if j ∈ regular then
    if l = .impulse then 0 else
      ∑ d : GoodNearChoices a j P l.conductor B,
        MvPowerSeries.coeff (a j-d.val.mask) R *
          PowerSeries.coeff (d.val.multiplier*u-d.val.correction (a j) L δ) l.series *
          d.val.weights P j
  else if l = .impulse then MvPowerSeries.coeff (a j) R else 0

theorem rowEntry_localValue
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (regular : Finset I) (f F B k NP : ℕ)
    (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
      regular f F B k L ρ δ)
    (residue : I → WindowResidue f) (cell : I → Fin k) (v : Y → S →₀ ℕ) {A : ℕ}
    (j : I) (i : MixedCopy m) (l : IntegralSeedLabel)
    (E : (e (.inl i.1)).Tag ≃ (S →₀ ℕ)) (R : RowRing S)
    (support : WindowTagSupports e N v F A)
    (shape : ∀ n t, t ∈ (e (.inl i.1)).terms n ↔ (e (.inl i.1)).smooth t ≤ n)
    (data : ∀ t, (e (.inl i.1)).initial t = 1 ∧ (e (.inl i.1)).smooth t = index S (E t) ∧
      (e (.inl i.1)).scalar t = MvPowerSeries.coeff (E t) R ∧ (e (.inl i.1)).seed t = l)
    (pbudget : ∀ p : S, l.conductor.factorization p.val+NP ≤ K₀)
    (boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P q).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh q
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0)
    (large : 1 < L) :
    let u j := grid.u j (residue j) (cell j)
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    (j ∈ regular → ∀ d : GoodNearChoices a j P l.conductor B, d.val.total (a j) L δ < u j*index S (a j)) →
    (∑ j, u j*index S (a j)) ≤ N → (N:ℝ) ≤ L^2 →
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i =
      localWindowValue P a L δ B regular j l R (u j) := by
  intro u s fits cut cut2
  unfold localWindowValue
  by_cases hj : j ∈ regular
  · rw [if_pos hj]
    by_cases imp : l = .impulse
    · rw [if_pos imp]
      apply sum_eq_zero
      intro word _
      exact ((word.property.typeOf.mp hj) ((data word.val.1.val).2.2.2.trans imp)).elim
    · rw [if_neg imp]
      exact regularOperatorRow hs cover regular f F B k NP grid residue cell v j hj i l imp
        E R support shape data pbudget boxCap nCap crt constant large (fits hj) cut cut2
  · rw [if_neg hj]
    exact impulseOperatorRow hs cover u regular j i hj (grid.impulse j hj (residue j) (cell j))
      l E R shape data cut constant

end ArticleI.Manuscript.WindowRawArrays
