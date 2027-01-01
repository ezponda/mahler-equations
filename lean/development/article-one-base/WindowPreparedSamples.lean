import WindowPreparedRows
import WindowFilterCosts
import WindowLocalBounds
import WindowPolarBounds
import WindowSampleBounds

/-! The prepared coefficient grids supply actual reciprocal samples.
Every Taylor and value bound is uniform before the radius. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I X Y : Type} [Fintype I] [Fintype X] {G : ℕ}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

theorem checkedSamplesOnGrid
    (hs : PrimeSet S) (Q : MvPolynomial S ℚ) (qu : MvPolynomial.constantCoeff (rationalOp Q) = 1)
    (label : X → IntegralSeedLabel) (R : X → RowRing S) (b : X → S →₀ ℕ)
    (regularity : ∀ i, (rationalOp Q : RowRing S)*R i =
      (Manuscript.rayMonomial S (b i) : MvPolynomial S K))
    {Ts : Alphabet} (sol : ∀ j, SolutionOn Ts (g j)) (z : X ⊕ Y → ℂ) (v : Y → S →₀ ℕ) {F A k₀ M : ℕ} [NeZero M]
    (support : ∀ N, WindowTagSupports e N v F A)
    (shape : ∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n)
    (dictionary : ∀ i, ∃ E : (e (.inl i)).Tag ≃ (S →₀ ℕ), ∀ t,
      (e (.inl i)).initial t = 1 ∧ (e (.inl i)).smooth t = index S (E t) ∧
        (e (.inl i)).scalar t = MvPowerSeries.coeff (E t) (R i) ∧ (e (.inl i)).seed t = label i)
    (stride B mass : ℕ) (massPositive : 1 ≤ mass) :
    ∃ k : ℕ, ∀ {a : I → S →₀ ℕ} {L ρ δ mesh : ℝ} {w : ℕ}
      {regular : Finset I} (b : SignedSampleGrid a L ρ δ mesh G F B M (k₀+1) w stride mass regular e P₀),
      2 ≤ w → 1 < L →
      ∀ (res : I → WindowResidue M) (cell : I → Fin (k₀+1)),
        let u j := b.grid.u j (res j) (cell j)
        let s := taggedSlotSpec (G := G) a δ mesh u regular
        let x := ∑ j, s.target j
        let A := windowPolarPolynomial (H := windowBoxSize S a L δ mesh) (P := b.filters) e s P₀ (x+w)
        (∀ j ∈ regular, ∀ (l : IntegralSeedLabel) (d : GoodNearChoices a j b.filters l.conductor B),
          d.val.total (a j) L δ < u j*index S (a j)) →
        ∃ sample : Sample g z P₀ k w, sample.x = x ∧ sample.W = b.W ∧ sample.A = A := by
  obtain ⟨rF,filtered⟩ := windowFilterCosts (G := G) (I := I) (e := e) (P₀ := P₀) sol mass massPositive
  obtain ⟨rR,rows⟩ := localWindowPolynomialCost (G := G) (I := I) hs Q qu label R b regularity stride B mass massPositive
  obtain ⟨rP,polar⟩ := polarBoundFromRows (I := I) (π := WindowBoxTag S G I) e sol z P₀ rR
  let r := max rF rP
  refine ⟨stride+1+2*r+(stride+2)*r,?_⟩
  intro a L ρ δ mesh w regular grid two large res cell u s x A' fit
  have one : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have f1 : (w:ℝ)^rF ≤ (w:ℝ)^r := pow_le_pow_right₀ one (le_max_left _ _)
  have p1 : (w:ℝ)^rP ≤ (w:ℝ)^r := pow_le_pow_right₀ one (le_max_right _ _)
  have caps := grid.coefficients res cell
  have cap (j : I) : u j*index S (a j) ≤ w^stride :=
    (single_le_sum (f := fun j => u j*index S (a j)) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans caps.2.1
  have up (j : I) : 0 < u j := by
    by_cases hj : j ∈ regular
    · exact Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans large) ρ).trans_le
        (grid.grid.unit j hj (res j) (cell j)).1)
    · change 0 < grid.grid.u j (res j) (cell j)
      rw [grid.grid.impulse j hj]
      exact Nat.one_pos
  have H (m : P₀.support) (j : I) (i : MixedCopy m.val) :
      ‖embed (rowEntry (e := e) (N := x+w) (H := windowBoxSize S a L δ mesh)
        (P := grid.filters) s j i)‖ ≤ (w:ℝ)^rR := by
    rw [grid.rowValue hs large label R v support shape dictionary res cell m j i (fun hj d => fit j hj _ d)]
    exact rows w two a L δ mesh grid.filters regular j i.1 (u j)
      ((Nat.le_mul_of_pos_left _ (up j)).trans (cap j))
      ((Nat.le_mul_of_pos_right _ (indexPos hs (a j))).trans (cap j))
      (fun q hq => ⟨grid.constant q hq,grid.mass q hq⟩)
  obtain ⟨hF,cF⟩ := filtered (a := a) (L := L) (ρ := ρ) (δ := δ) (mesh := mesh)
    (F := F) (B := B) (f := M) (k := k₀+1) (w := w) (stride := stride) (regular := regular) grid two
  obtain ⟨hP,cP⟩ := polar w (x+w) two s H
  exact signedGridSampleOfBounds grid res cell z two r
    (hF.raise f1 (le_max_left _ _) (by positivity)) (hP.raise p1 (le_max_right _ _) (by positivity))
    (cF.trans f1) (cP.trans p1)

end ArticleI.Manuscript.WindowRawArrays
