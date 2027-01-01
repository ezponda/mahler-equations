import CandidateI.Thin.ConsIdent
import CandidateI.Thin.ConsBase
import ArticleOne.I4BaseRegion
import ArticleOne.I4BaseOmit
import CandidateI.Places

/-!
# Proposition 16.1 (`grid:convex`), values: the case of Theorem `thin`

Article I, Proposition `grid:convex`, values: the translates `F(z^{s(v)})`, `v ∈ C`, of one
function `F = F_B`. For `B` with finite trace at a prime `p` (the hypothesis of Theorem `thin`),
at every place `v` of every number field with `|α|_v < 1`, `α ≠ 0`, the values of the translates
satisfy the rank-and-ideal statement (`grid_thin`; the list of translates has trace inside that of
`B`, `gridList_trace`). For a saturated `C` and `F` with `D(V)F = z`, `D(0) = 1` (the case of
`I4Base.regionRank`), the transcendence degree is `|C| − |C ⊖ E_Δ|` (`grid_thin_rank`).
Case `dim_ℚ L(D) ≤ 2` (`grid_dim2`): the same at every contracting place, from
`CandidateI.Places.atPlaceValues` (the new Theorem A(1)), with the values `values51` and their
absolute convergence. Omitted coordinates (`grid_thin_omitted`, `grid_dim2_omitted`): for
`U ⊆ C`, transcendence degree `|U| + rank H − |C ⊖ E_Δ|`, `H` = `omitted C U D`
(`I4Base.regionOmitted`).
The form for a general symbol `B`, with the ideal by rows and the case of the seed `ι`, is in
`CandidateI.GridConvex`; the statements with a count in this file are for `D(V)F = z` only.
Difference: the ideal is stated as the span of the generic linear relations (`generators`), not as
the rows at `C ⊖ E_Δ` (the complex-case identification `I4Base.regionIdeal` was not transported).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base I4Base.Operators Finset
open CandidateI.Thin.Final CandidateI.Thin.Cons
open BetaI
open scoped Classical

namespace CandidateI.BridgeGrid
noncomputable section

variable {S : Alphabet}

/-- The symbols `X^v B`, `v ∈ C`. -/
def gridList {L : Labels} (C : Region S) (B : L → RowRing S) : C → L → RowRing S :=
  fun a j => MvPowerSeries.monomial a.val (1 : K) * B j

theorem gridList_action (hs : PrimeSet S) {L : Labels} (C : Region S) (B : L → RowRing S)
    (a : C) : action hs (gridList C B a) = translates C (action hs B) a := by
  unfold translates gridList
  exact (V_action hs B a.val rfl).symm

theorem gridList_regular {L : Labels} (C : Region S) {B : L → RowRing S}
    (reg : ∀ j, RegularOperator S (B j)) : ∀ a j, RegularOperator S (gridList C B a j) := by
  intro a j
  obtain ⟨N, P, hP, hPB⟩ := reg j
  refine ⟨MvPolynomial.monomial a.val 1 * N, P, hP, ?_⟩
  simp only [gridList]
  rw [mul_left_comm, hPB, MvPolynomial.coe_mul, MvPolynomial.coe_monomial]

theorem gridList_trace (hs : PrimeSet S) {L : Labels} (C : Region S) (B : L → RowRing S)
    (p : ℕ) : trace (gridList C B) p ⊆ trace (fun _ : Unit => B) p := by
  refine trace_sub_of_mul hs (F := C.image fun a => index S a) ?_ ?_ p
  · intro f hf
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hf
    exact (index_pos hs a).ne'
  · rintro t ⟨a, j, b, hb, rfl⟩
    simp only [gridList] at hb
    rw [MvPowerSeries.coeff_monomial_mul] at hb
    split_ifs at hb with hab
    · refine ⟨index S (b - a.val), ⟨(), j, b - a.val, ?_, rfl⟩, index S a.val,
        Finset.mem_image_of_mem _ a.2, ?_⟩
      · intro h
        apply hb
        rw [h, mul_zero]
      · conv_lhs => rw [← tsub_add_cancel_of_le hab]
        rw [indexAdd]
    · exact absurd rfl hb

/-- **Proposition 16.1, values, case of Theorem `thin`**: rank and ideal for the translates. -/
theorem grid_thin (hs : PrimeSet S) {L : Labels} (B : L → RowRing S)
    (reg : ∀ j, RegularOperator S (B j)) (C : Region S) {p : ℕ} (hp : p.Prime)
    (fin : (trace (fun _ : Unit => B) p).Finite)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : C → I4Descenso.evaluationField v)
    (hy : ∀ a, Absolute φ (φ α) (translates C (action hs B) a) (y a)) :
    I4Descenso.Specialization.RankAndIdeal φ (translates C (action hs B)) α y := by
  have hy' : ∀ a, Absolute φ (φ α) (action hs (gridList C B a)) (y a) := fun a => by
    rw [gridList_action]
    exact hy a
  have hreg := gridList_regular C reg
  obtain ⟨hA, -⟩ := thin_ac_proved S hs L C (gridList C B) hreg p hp
    (fin.subset (gridList_trace hs C B p)) E v φ α nz lt y hy'
  have h := rankAndIdeal_of_partA hs (gridList C B) hreg φ α y hA
  have hfun : (fun a => action hs (gridList C B a)) = translates C (action hs B) :=
    funext (gridList_action hs C B)
  rwa [hfun] at h

/-- The single-entry symbol `1/D` at the seed `ι`. -/
def scalarSymbol (D : MvPolynomial S K) : ({none} : Labels) → RowRing S :=
  fun _ => ((D : MvPolynomial S K) : RowRing S)⁻¹

theorem coe_constantCoeff {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) :
    MvPowerSeries.constantCoeff ((D : MvPolynomial S K) : RowRing S) = 1 := by
  rw [MvPolynomial.constantCoeff_eq] at u
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, u]

theorem scalarSymbol_regular {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) :
    ∀ j, RegularOperator S (scalarSymbol D j) := fun _ =>
  ⟨1, D, u, by
    rw [scalarSymbol, MvPowerSeries.mul_inv_cancel _ (by rw [coe_constantCoeff u]; exact one_ne_zero),
      MvPolynomial.coe_one]⟩

/-- `F` with `D(V)F = z`, `F(0) = 0` is `F_B` for the symbol `1/D` at `ι`. -/
theorem eq_action_scalarSymbol (hs : PrimeSet S) {D : MvPolynomial S K}
    (u : MvPolynomial.constantCoeff D = 1) {f : Series} (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) : f = action hs (scalarSymbol D) := by
  have hD : D ≠ 0 := fun h => by
    rw [h, map_zero] at u
    exact zero_ne_one u
  have heq : ∀ j : ({none} : Labels), ((D : MvPolynomial S K) : RowRing S) * scalarSymbol D j =
      ((1 : MvPolynomial S K) : RowRing S) := fun j => by
    rw [scalarSymbol, MvPowerSeries.mul_inv_cancel _ (by rw [coe_constantCoeff u]; exact one_ne_zero),
      MvPolynomial.coe_one]
  refine ArticleI.uniqueness hs hD (by rw [z, action_zero]) ?_
  rw [action_clear hs _ D (fun _ => 1) heq, e]
  unfold expression
  rw [Finset.sum_eq_single (⟨none, Finset.mem_singleton_self _⟩ : ({none} : Labels))]
  · rw [opOne]
    exact impulseSeed.symm
  · intro j _ hj
    exact absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Proposition 16.1, values, case of Theorem `thin`, with the rank**: for a saturated `C` and
`F` with `D(V)F = z`, transcendence degree `|C| − |C ⊖ E_Δ|` at every contracting place. -/
theorem grid_thin_rank (hs : PrimeSet S) {C : Region S} (sat : Saturated C)
    {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) {f : Series}
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) {p : ℕ}
    (hp : p.Prime) (fin : (trace (fun _ : Unit => scalarSymbol D) p).Finite)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : C → I4Descenso.evaluationField v)
    (hy : ∀ a, Absolute φ (φ α) (translates C f a) (y a)) :
    I4Descenso.Specialization.RankAndIdeal φ (translates C f) α y ∧
      (let _ := φ.toAlgebra
       Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((C.card - (Erode C D).card : ℕ) : Cardinal)) := by
  have hf := eq_action_scalarSymbol hs u z e
  have hy' : ∀ a, Absolute φ (φ α) (translates C (action hs (scalarSymbol D)) a) (y a) := by
    rw [← hf]
    exact hy
  have h := grid_thin hs (scalarSymbol D) (scalarSymbol_regular u) C hp fin E v φ α nz lt y hy'
  rw [← hf] at h
  refine ⟨h, ?_⟩
  have hr := regionRank hs sat u z e
  have h1 := h.1
  rw [hr] at h1
  exact h1

/-- The class rank of the translates on `U ⊆ C`: `|U| + rank H − |C ⊖ E_Δ|`. -/
theorem classRank_omitted (hs : PrimeSet S) {C U : Region S} (sat : Saturated C) (sub : U ⊆ C)
    {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) {f : Series}
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) :
    ArticleI.classRank (translates U f) =
      U.card + Module.finrank K (LinearMap.range (omitted C U D)) - (Erode C D).card := by
  rw [← regionOmitted hs sat u z e sub, Nat.add_sub_cancel]

/-- **Omitted coordinates, case of Theorem `thin`**: for `U ⊆ C`, transcendence degree
`|U| + rank H − |C ⊖ E_Δ|` at every contracting place. -/
theorem grid_thin_omitted (hs : PrimeSet S) {C U : Region S} (sat : Saturated C) (sub : U ⊆ C)
    {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) {f : Series}
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) {p : ℕ}
    (hp : p.Prime) (fin : (trace (fun _ : Unit => scalarSymbol D) p).Finite)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : U → I4Descenso.evaluationField v)
    (hy : ∀ a, Absolute φ (φ α) (translates U f a) (y a)) :
    I4Descenso.Specialization.RankAndIdeal φ (translates U f) α y ∧
      (let _ := φ.toAlgebra
       Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((U.card + Module.finrank K (LinearMap.range (omitted C U D)) - (Erode C D).card : ℕ) :
          Cardinal)) := by
  have hf := eq_action_scalarSymbol hs u z e
  have hy' : ∀ a, Absolute φ (φ α) (translates U (action hs (scalarSymbol D)) a) (y a) := by
    rw [← hf]
    exact hy
  have h := grid_thin hs (scalarSymbol D) (scalarSymbol_regular u) U hp fin E v φ α nz lt y hy'
  rw [← hf] at h
  refine ⟨h, ?_⟩
  have h1 := h.1
  rw [classRank_omitted hs sat sub u z e] at h1
  exact h1

/-- **Case `dim_ℚ L(D) ≤ 2`, any finite set of translates**: absolute convergence and rank and
ideal at every contracting place (the new Theorem A(1), `Places.atPlaceValues`). -/
theorem translates_dim2 (hs : PrimeSet S) (U : Region S) {D : MvPolynomial S K}
    (u : MvPolynomial.constantCoeff D = 1) {f : Series} (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) (hd : Module.finrank ℚ (Width.diffSpan D) ≤ 2)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ a, Absolute φ (φ α) (translates U f a) (values51 φ α (translates U f) a)) ∧
      I4Descenso.Specialization.RankAndIdeal φ (translates U f) α
        (values51 φ α (translates U f)) := by
  have hD : D ≠ 0 := fun h => by
    rw [h, map_zero] at u
    exact zero_ne_one u
  have hmono : ∀ a : U, translates U f a = applyOp S (MvPolynomial.monomial a.val 1) f :=
    fun a => (opMonomial _ _).symm
  have hz : ∀ a, PowerSeries.constantCoeff (translates U f a) = 0 := fun a => by
    rw [hmono]
    exact opNormalized _ z
  have hr : ∀ a, AllowedRHS (applyOp S D (translates U f a)) := by
    intro a
    rw [hmono, ← opMul hs _ _ z, mul_comm, opMul hs _ _ z, e]
    have h2 : applyOp S (MvPolynomial.monomial a.val 1) PowerSeries.X =
        expression S ({none} : Labels) (fun _ => MvPolynomial.monomial a.val 1) := by
      unfold expression
      rw [Finset.sum_eq_single (⟨none, Finset.mem_singleton_self _⟩ : ({none} : Labels))]
      · rw [← impulseSeed]
        rfl
      · intro j _ hj
        exact absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h2]
    exact expressionAllowed hs _
  have hd' : Module.finrank ℚ (Width.diffSpace fun _ : U => D) ≤ 2 :=
    (Submodule.finrank_mono (iSup_le fun _ => le_rfl)).trans hd
  obtain ⟨abs, loc, -⟩ := Places.atPlaceValues (f := translates U f) hs (fun _ => D)
    (fun _ => hD) hz hr hd' v φ nz lt
  exact ⟨abs, loc.1⟩

/-- **Proposition 16.1, values, case `dim_ℚ L(D) ≤ 2`**, at every contracting place: rank, ideal
and transcendence degree `|C| − |C ⊖ E_Δ|`. -/
theorem grid_dim2 (hs : PrimeSet S) {C : Region S} (sat : Saturated C) {D : MvPolynomial S K}
    (u : MvPolynomial.constantCoeff D = 1) {f : Series} (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) (hd : Module.finrank ℚ (Width.diffSpan D) ≤ 2)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ a, Absolute φ (φ α) (translates C f a) (values51 φ α (translates C f) a)) ∧
      I4Descenso.Specialization.RankAndIdeal φ (translates C f) α
        (values51 φ α (translates C f)) ∧
      (let _ := φ.toAlgebra
       Algebra.trdeg K (IntermediateField.adjoin K (Set.range (values51 φ α (translates C f)))) =
        ((C.card - (Erode C D).card : ℕ) : Cardinal)) := by
  obtain ⟨abs, loc⟩ := translates_dim2 hs C u z e hd v φ nz lt
  refine ⟨abs, loc, ?_⟩
  have h1 := loc.1
  rw [regionRank hs sat u z e] at h1
  exact h1

/-- **Omitted coordinates, case `dim_ℚ L(D) ≤ 2`**, at every contracting place. -/
theorem grid_dim2_omitted (hs : PrimeSet S) {C U : Region S} (sat : Saturated C) (sub : U ⊆ C)
    {D : MvPolynomial S K} (u : MvPolynomial.constantCoeff D = 1) {f : Series}
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X)
    (hd : Module.finrank ℚ (Width.diffSpan D) ≤ 2)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    (∀ a, Absolute φ (φ α) (translates U f a) (values51 φ α (translates U f) a)) ∧
      I4Descenso.Specialization.RankAndIdeal φ (translates U f) α
        (values51 φ α (translates U f)) ∧
      (let _ := φ.toAlgebra
       Algebra.trdeg K (IntermediateField.adjoin K (Set.range (values51 φ α (translates U f)))) =
        ((U.card + Module.finrank K (LinearMap.range (omitted C U D)) - (Erode C D).card : ℕ) :
          Cardinal)) := by
  obtain ⟨abs, loc⟩ := translates_dim2 hs U u z e hd v φ nz lt
  refine ⟨abs, loc, ?_⟩
  have h1 := loc.1
  rw [classRank_omitted hs sat sub u z e] at h1
  exact h1

end
end CandidateI.BridgeGrid
