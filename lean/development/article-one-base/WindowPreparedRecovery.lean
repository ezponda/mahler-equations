import WindowCoordinate
import WindowLocalProjection
import WindowBandSamples
import WindowPreparedRows

/-! Recover the nonzero ray coordinate on a Cartesian family of
actual signed windows. Each row tuple retains its own fixed filter. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {X Y : Type} [Fintype X] [Fintype Y]
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

theorem preparedWindowRecovery
    (hs : PrimeSet S) (label : X → IntegralSeedLabel) (R : X → RowRing S)
    (m₀ : P₀.support) (top : WindowTop label P₀ m₀)
    (z : X ⊕ Y → ℂ) (v : Y → S →₀ ℕ) {F A k₀ M : ℕ} [NeZero M]
    (divides : ∀ i, (label i).conductor ∣ M) (ord : ∀ i, (label i).order ≤ k₀)
    (support : ∀ N, WindowTagSupports e N v F A)
    (shape : ∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n)
    (dictionary : ∀ i, ∃ E : (e (.inl i)).Tag ≃ (S →₀ ℕ), ∀ t,
      (e (.inl i)).initial t = 1 ∧ (e (.inl i)).smooth t = index S (E t) ∧
        (e (.inl i)).scalar t = MvPowerSeries.coeff (E t) (R i) ∧ (e (.inl i)).seed t = label i) :
    let I := MixedCopy m₀.val
    let V (j : I) := Fin (Fintype.card {i // label i = label j.1})
    let col (j : I) : V j ≃ {i // label i = label j.1} := (Fintype.equivFin _).symm
    let regular := regularCopies label m₀.val
    let U := (ZMod M)ˣ × Fin (k₀+1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ρ δ mesh : ℝ} {G B w stride mass : ℕ}
      (large : 1 < L) (ρp : 0 ≤ ρ)
      (a : ∀ j : I, V j → S →₀ ℕ)
      (basis : ∀ j : I, Matrix (V j) (V j) ℚ)
      (readMatrix : ∀ j r i, algebraMap ℚ K (basis j r i) =
        MvPowerSeries.coeff (a j r) (R (col j i).val))
      (unit : ∀ j, (basis j).det ≠ 0)
      (grid : ∀ t : ∀ j, V j,
        SignedSampleGrid (fun j => a j (t j)) L ρ δ mesh G F B M (k₀+1) w stride mass regular e P₀)
      (room : ∀ (t : ∀ j, V j) (i : I) (hi : i ∈ regular)
        (l : IntegralSeedLabel) (d : GoodNearChoices (fun j => a j (t j)) i (grid t).filters l.conductor B)
        (b : U), d.val.total (a i (t i)) L δ <
          (grid t).grid.u i (WindowResidue.ofUnit b.1) b.2*index S (a i (t i))),
      let N (t : ∀ j, V j) (b : I → U) :=
        (∑ j, (grid t).grid.u j (WindowResidue.ofUnit (b j).1) (b j).2*index S (a j (t j)))+w
      let spec (t : ∀ j, V j) (b : I → U) :=
        taggedSlotSpec (G := G) (fun j => a j (t j)) δ mesh
          (fun j => (grid t).grid.u j (WindowResidue.ofUnit (b j).1) (b j).2) regular
      let rowInverse (j : I) (r : V j) := (((basis j)⁻¹ ((col j).symm ⟨j.1,rfl⟩) r:ℚ):ℂ)
      ∃ weights : (∀ j, V j) → I → U → ℂ,
        (∀ t j, ∑ b, ‖weights t j b‖ ≤ C) ∧
        (∑ t : ∀ j, V j, (∏ j, rowInverse j (t j)) *
          ∑ b : I → U, (∏ j, weights t j (b j)) *
            MvPolynomial.aeval z (windowPolarPolynomial (H := windowBoxSize S (fun j => a j (t j)) L δ mesh)
              (P := (grid t).filters) e (spec t b) P₀ (N t b))) =
          MvPolynomial.aeval (z ∘ Sum.inr) (rayCoordinate P₀ m₀) := by
  intro I V col regular U
  choose C nn projection using fun j : I => projectLocalWindowSlot (label j.1) (divides j.1) (ord j.1)
  let bound := ∑ j : I, C j
  refine ⟨bound,sum_nonneg (fun _ _ => nn _),?_⟩
  intro L ρ δ mesh G B w stride mass large ρp a basis readMatrix unit b room N spec rowInverse
  let Q : (∀ j, V j) → I → ℕ := fun t j => index S (a j (t j))
  let P (t : ∀ j, V j) := (b t).filters
  let H (t : ∀ j, V j) := windowBoxSize (J := G) S (fun j => a j (t j)) L δ mesh
  let K (t : ∀ j, V j) (j : I) (c : U) := (b t).grid.u j (WindowResidue.ofUnit c.1) c.2
  have readTarget (j : I) : j ∈ regular ↔ label j.1 ≠ .impulse := by simp [regular,regularCopies]
  choose localWeights cap contract using fun (t : ∀ j, V j) (j : I) =>
    projection j hs (fun j => a j (t j)) (P t) regular j (b t).grid large ρp (b t).nodeLower
      (readTarget j) (fun hj l d r s => room t j hj l d (r,s))
  let weights (t : ∀ j, V j) (j : I) (b : U) := localWeights t j b.1 b.2
  refine ⟨weights,?_,?_⟩
  · intro t j
    rw [Fintype.sum_prod_type]
    exact (cap t j).trans (single_le_sum (fun j _ => nn j) (mem_univ j))
  let slot (t : ∀ j, V j) (j : I) (i : X) (c : U) : ℂ :=
    embed (localWindowValue (P t) (fun j => a j (t j)) L δ B regular j (label i) (R i) (K t j c))
  let row (j : I) (t : V j) (i : X) := embed (MvPowerSeries.coeff (a j t) (R i))
  have dual (j : I) (i : X) (hi : label j.1 = label i) :
      (∑ t, rowInverse j t*row j t i) = if i = j.1 then 1 else 0 := by
    let y : V j := (col j).symm ⟨i,hi.symm⟩
    let x : V j := (col j).symm ⟨j.1,rfl⟩
    have equality := congrArg (fun M : Matrix (V j) (V j) ℚ => M x y)
      (Matrix.nonsing_inv_mul (basis j) (isUnit_iff_ne_zero.mpr (unit j)))
    have eq (r : V j) : row j r i = ((basis j r y:ℚ):ℂ) := by
      have h := congrArg embed (readMatrix j r y)
      rw [show (col j y).val = i from congrArg Subtype.val ((col j).apply_symm_apply _)] at h
      have eq : algebraMap ℚ ℂ (basis j r y) = ((basis j r y:ℚ):ℂ) := rfl
      change (algebraMap ArticleI.K ℂ) ((algebraMap ℚ ArticleI.K) (basis j r y)) = _ at h
      rw [← IsScalarTower.algebraMap_apply ℚ ArticleI.K ℂ,eq] at h
      exact h.symm
    have same : x = y ↔ i = j.1 := by
      constructor
      · intro p
        simpa [x,y] using (congrArg (fun t => (col j t).val) p).symm
      · intro h
        subst i
        rfl
    have h := congrArg (fun q : ℚ => (q:ℂ)) equality
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    simp only [Rat.cast_sum,Rat.cast_mul,apply_ite,Rat.cast_one,Rat.cast_zero] at h
    simp_rw [eq]
    by_cases hEq : i = j.1 <;> simpa only [rowInverse,x,y,same,hEq,if_true,if_false] using h
  have localRead (t : ∀ j, V j) (c : I → U) (m : P₀.support) (j : I) (i : MixedCopy m.val) :
      embed (rowEntry (e := e) (N := N t c) (H := H t) (P := P t) (spec t c) j i) =
        slot t j i.1 (c j) := by
    have h := (b t).rowValue hs large label R v support shape dictionary
      (fun j => WindowResidue.ofUnit (c j).1) (fun j => (c j).2) m j i
      (fun hj d => room t j hj (label i.1) d (c j))
    have eq : N t c = (∑ j, (spec t c).target j)+w := rfl
    rw [eq]
    exact congrArg embed h
  let entry (t : ∀ j, V j) (m : P₀.support) (j : I) (i : MixedCopy m.val) (c : U) := slot t j i.1 c
  have split (t : ∀ j, V j) (j : I) (i : X) :
      (∑ c : U, weights t j c*slot t j i c) =
        ∑ r, ∑ s, localWeights t j r s*slot t j i (r,s) :=
    Fintype.sum_prod_type (fun c : U => weights t j c*slot t j i c)
  apply recoverWindowCoordinate (e := e) label top z V
    (fun t => windowBoxPositions S G (fun j => a j (t j)) δ mesh) N spec H P
    weights rowInverse row dual entry localRead
  · intro t m j i nz
    have pr := contract t j (label i.1) (R i.1) (divides i.1) (ord i.1)
    have nz' : (∑ r, ∑ s, localWeights t j r s * slot t j i.1 (r,s)) ≠ 0 := by
      rw [← split]
      exact nz
    exact (pr.1 nz').1
  · intro t m j i nz
    have pr := contract t j (label i.1) (R i.1) (divides i.1) (ord i.1)
    have nz' : (∑ r, ∑ s, localWeights t j r s * slot t j i.1 (r,s)) ≠ 0 := by
      rw [← split]
      exact nz
    exact (pr.1 nz').2
  · intro t m j i eq
    change (∑ c : U, weights t j c*slot t j i.1 c) = _
    rw [split]
    have pr := contract t j (label i.1) (R i.1) (divides i.1) (ord i.1)
    simpa only [weights,entry,slot,K,P,row,eq_comm (a := label i.1)] using pr.2 eq

end ArticleI.Manuscript.WindowRawArrays
