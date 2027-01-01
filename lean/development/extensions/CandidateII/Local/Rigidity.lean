import Core.Return171
import CandidateII.Joint.PrintedLocal
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# Rigidity of the scalar operator, for fractions (Article II, Lemma 3.6, `norm:rigid`)

Printed statement: use additive polynomials over `Ω` with composition written as multiplication, so
`τ c = c^ℓ τ` with `τ(Y) = Y^ℓ`; `σ` acts on the coefficients and fixes `τ`. At a site satisfying (K1) put
`L_0 = a + b τ`, `ab ≠ 0`. Every nonzero fraction `Σ` of additive polynomials over `Ω` with
`Σ L_0 = L_0 σΣ` belongs to `F_ℓ^×`.

* `AddPoly ℓ Ω`: the ring of additive polynomials, product = composition (`tau_mul`: `τ c = c^ℓ τ`). It has no
  zero divisors and satisfies the left Ore condition, so its nonzero elements can be inverted.
* `AddFrac ℓ Ω`: the division ring of left fractions `P⁻¹ Q`; `ofPoly` is the inclusion and `twistFrac` the action
  of `σ` (`twistFrac_ofPoly`: on polynomials it is the action on coefficients).
* `rigidity_of_fractions`: the lemma, for any `a, b ≠ 0` in `Ω` such that (K1) holds for `a` compared with itself,
  with the constant factor `γ`.
* `rigidity_at_site`: the same at every site under (K1)-(K3) as printed.

The stable theorem `II171.lemma36` is the statement for a pair of polynomials `P, Q` with a common left multiplier;
here the passage to fractions is proved.

Difference: none. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open Polynomial II131 II140 II142 II143 II144 II150 II155 II171
open scoped nonZeroDivisors

section Ring
variable (Ω : Type) [Field Ω]

/-- The additive polynomials, as a subgroup of the ring of polynomials. -/
def additiveSubgroup : AddSubgroup (Polynomial Ω) where
  carrier := {P | AdditiveEval P}
  zero_mem' := .zero
  add_mem' h k := AdditiveEval.plus h k
  neg_mem' {P} h := by
    have := AdditiveEval.minus AdditiveEval.zero h
    rwa [zero_sub] at this

/-- The ring of additive polynomials over `Ω`; the product is the composition. The prime `ℓ` is the characteristic
of `Ω` and is kept as a parameter. -/
def AddPoly (_ℓ : ℕ) (Ω : Type) [Field Ω] : Type := additiveSubgroup Ω

variable {ℓ : ℕ} {Ω}

instance : AddCommGroup (AddPoly ℓ Ω) := inferInstanceAs (AddCommGroup (additiveSubgroup Ω))

variable [Infinite Ω]

instance : Ring (AddPoly ℓ Ω) where
  __ := (inferInstance : AddCommGroup (AddPoly ℓ Ω))
  mul P Q := ⟨P.1.comp Q.1, AdditiveEval.after P.2 Q.2⟩
  one := ⟨X, .id⟩
  mul_assoc P Q R := Subtype.ext (comp_assoc P.1 Q.1 R.1)
  one_mul P := Subtype.ext (X_comp (p := P.1))
  mul_one P := Subtype.ext (comp_X (p := P.1))
  zero_mul P := Subtype.ext (zero_comp (p := P.1))
  mul_zero P := Subtype.ext (by
    change P.1.comp 0 = 0
    rw [comp_zero, AdditiveEval.origin P.2, map_zero])
  left_distrib P Q R := Subtype.ext (AdditiveEval.rightAdd P.2 Q.1 R.1)
  right_distrib P Q R := Subtype.ext (add_comp (p := P.1) (q := Q.1) (r := R.1))

theorem AddPoly.val_mul (P Q : AddPoly ℓ Ω) : (P * Q).1 = P.1.comp Q.1 := rfl
theorem AddPoly.val_one : (1 : AddPoly ℓ Ω).1 = X := rfl
theorem AddPoly.val_zero : (0 : AddPoly ℓ Ω).1 = 0 := rfl

theorem AddPoly.val_ne_zero {P : AddPoly ℓ Ω} (h : P ≠ 0) : P.1 ≠ 0 := fun e => h (Subtype.ext e)

instance : Nontrivial (AddPoly ℓ Ω) :=
  ⟨⟨1, 0, fun h => X_ne_zero (R := Ω) (congrArg Subtype.val h)⟩⟩

instance : NoZeroDivisors (AddPoly ℓ Ω) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} h := by
    by_contra! hn
    exact poscomp P.2 Q.2 (AddPoly.val_ne_zero hn.1) (AddPoly.val_ne_zero hn.2) (congrArg Subtype.val h)

/-- The polynomial `c Y`, that is, the constant `c` of the twisted polynomial ring. -/
def constant (c : Ω) : AddPoly ℓ Ω := ⟨C c * X, fun x y => by simp [mul_add]⟩

variable [hp : Fact ℓ.Prime] [CharP Ω ℓ]

/-- The polynomial `Y^ℓ`. -/
def tau : AddPoly ℓ Ω := ⟨X ^ ℓ, fun x y => by simp [add_pow_char]⟩

/-- The rule `τ c = c^ℓ τ`. -/
theorem tau_mul (c : Ω) : (tau : AddPoly ℓ Ω) * constant c = constant (c ^ ℓ) * tau := by
  apply Subtype.ext
  rw [AddPoly.val_mul, AddPoly.val_mul]
  simp [tau, constant, mul_pow]

/-- The operator `L_0 = a + b τ`. -/
def scalarOperator (a b : Ω) : AddPoly ℓ Ω := constant a + constant b * tau

theorem scalarOperator_val (a b : Ω) : (scalarOperator a b : AddPoly ℓ Ω).1 = block ℓ a b := by
  change C a * X + (C b * X).comp (X ^ ℓ) = _
  simp [block]

/-- Two nonzero elements have a common left multiple `U P = V Q` with `U ≠ 0`. -/
theorem left_multiple (P : AddPoly ℓ Ω) {Q : AddPoly ℓ Ω} (hQ : Q ≠ 0) :
    ∃ U V : AddPoly ℓ Ω, U ≠ 0 ∧ U * P = V * Q := by
  obtain ⟨U, V, h⟩ := II142.common ℓ P.2 Q.2 (Or.inr (AddPoly.val_ne_zero hQ))
  refine ⟨⟨U, h.left⟩, ⟨V, h.right⟩, fun e => ?_, Subtype.ext h.rel⟩
  have hU : U = 0 := congrArg Subtype.val e
  have hV : V ≠ 0 := h.some.resolve_left (not_not.mpr hU)
  have rel := h.rel
  rw [hU, zero_comp] at rel
  exact poscomp h.right Q.2 hV (AddPoly.val_ne_zero hQ) rel.symm

instance : OreLocalization.OreSet (AddPoly ℓ Ω)⁰ :=
  Classical.choice (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun P s => by
    obtain ⟨U, V, hU, e⟩ := left_multiple P (nonZeroDivisors.coe_ne_zero s)
    exact ⟨V, ⟨U, mem_nonZeroDivisors_of_ne_zero hU⟩, e⟩)

/-- The division ring of the fractions `P⁻¹ Q` of additive polynomials. -/
abbrev AddFrac (ℓ : ℕ) (Ω : Type) [Field Ω] [Infinite Ω] [Fact ℓ.Prime] [CharP Ω ℓ] : Type := OreLocalization (AddPoly ℓ Ω)⁰ (AddPoly ℓ Ω)

/-- The inclusion of the additive polynomials. -/
def ofPoly : AddPoly ℓ Ω →+* AddFrac ℓ Ω := OreLocalization.numeratorRingHom

theorem ofPoly_injective : Function.Injective (ofPoly : AddPoly ℓ Ω → AddFrac ℓ Ω) :=
  OreLocalization.numeratorHom_inj fun _ h => (mem_nonZeroDivisors_iff.mp h).1

theorem ofPoly_ne_zero {P : AddPoly ℓ Ω} (h : P ≠ 0) : ofPoly P ≠ 0 :=
  (map_ne_zero_iff _ ofPoly_injective).mpr h

/-- Every element of the division ring is a left fraction `P⁻¹ Q`. -/
theorem exists_fraction (S : AddFrac ℓ Ω) :
    ∃ P Q : AddPoly ℓ Ω, P ≠ 0 ∧ S = (ofPoly P)⁻¹ * ofPoly Q := by
  induction S using OreLocalization.ind with
  | _ r s =>
    have hs : (s : AddPoly ℓ Ω) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    refine ⟨s, r, hs, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ (ofPoly_ne_zero hs)]
    exact OreLocalization.mul_cancel

/-- The action of `σ` on the coefficients of additive polynomials. It fixes `τ` (`twist_tau`). -/
def twist (σ : Ω ≃+* Ω) : AddPoly ℓ Ω →+* AddPoly ℓ Ω where
  toFun P := ⟨tw σ P.1, II143.add σ P.2⟩
  map_one' := Subtype.ext (Polynomial.map_X _)
  map_mul' P Q := Subtype.ext (II143.comp σ P.1 Q.1)
  map_zero' := Subtype.ext (Polynomial.map_zero _)
  map_add' _ _ := Subtype.ext (Polynomial.map_add _)

omit hp [CharP Ω ℓ] in
theorem twist_val (σ : Ω ≃+* Ω) (P : AddPoly ℓ Ω) : (twist σ P).1 = tw σ P.1 := rfl

theorem twist_tau (σ : Ω ≃+* Ω) : twist σ (tau : AddPoly ℓ Ω) = tau :=
  Subtype.ext (by
    change (X ^ ℓ : Polynomial Ω).map σ.toRingHom = X ^ ℓ
    rw [Polynomial.map_pow, Polynomial.map_X])

omit hp [CharP Ω ℓ] in
theorem twist_ne_zero (σ : Ω ≃+* Ω) {P : AddPoly ℓ Ω} (h : P ≠ 0) : twist σ P ≠ 0 := fun e =>
  AddPoly.val_ne_zero h ((Polynomial.map_eq_zero_iff σ.toRingHom.injective).mp (congrArg Subtype.val e))

/-- The action of `σ` on the fractions. -/
def twistFrac (σ : Ω ≃+* Ω) : AddFrac ℓ Ω →+* AddFrac ℓ Ω :=
  OreLocalization.universalHom (ofPoly.comp (twist σ))
    { toFun := fun s => Units.mk0 (ofPoly (twist σ s.1))
        (ofPoly_ne_zero (twist_ne_zero σ (nonZeroDivisors.coe_ne_zero s)))
      map_one' := Units.ext (by simp)
      map_mul' := fun s s' => Units.ext (by simp) }
    fun _ => rfl

theorem twistFrac_ofPoly (σ : Ω ≃+* Ω) (P : AddPoly ℓ Ω) : twistFrac σ (ofPoly P) = ofPoly (twist σ P) :=
  OreLocalization.universalHom_commutes _ _ _

/-- The equation `Σ L_0 = L_0 σΣ` for `Σ = P⁻¹ Q` gives a common left multiplier for `P` and `Q`. -/
theorem commutes_of_fraction (σ : Ω ≃+* Ω) {L P Q : AddPoly ℓ Ω} (hP : P ≠ 0)
    (e : (ofPoly P)⁻¹ * ofPoly Q * ofPoly L = ofPoly L * twistFrac σ ((ofPoly P)⁻¹ * ofPoly Q)) :
    Commutes σ L.1 P.1 Q.1 := by
  have p0 := ofPoly_ne_zero hP
  have s0 := ofPoly_ne_zero (twist_ne_zero σ hP)
  obtain ⟨U, V, hU, rel⟩ := left_multiple (P * L) (twist_ne_zero σ hP)
  have rel' : ofPoly U * (ofPoly P * ofPoly L) = ofPoly V * ofPoly (twist σ P) := by
    rw [← map_mul, ← map_mul, ← map_mul, rel]
  have h1 : ofPoly Q * ofPoly L =
      ofPoly P * ofPoly L * ((ofPoly (twist σ P))⁻¹ * ofPoly (twist σ Q)) := by
    rw [map_mul, map_inv₀, twistFrac_ofPoly, twistFrac_ofPoly, mul_assoc,
      inv_mul_eq_iff_eq_mul₀ p0] at e
    rw [e, mul_assoc]
  have h2 : ofPoly U * (ofPoly Q * ofPoly L) = ofPoly V * ofPoly (twist σ Q) := by
    rw [h1, ← mul_assoc, rel', mul_assoc, mul_inv_cancel_left₀ s0]
  have h3 : U * (Q * L) = V * twist σ Q := ofPoly_injective (by
    rw [map_mul, map_mul, map_mul, h2])
  exact ⟨U.1, V.1, U.2, V.2, AddPoly.val_ne_zero hU, congrArg Subtype.val rel, congrArg Subtype.val h3⟩

end Ring

section Rigidity
variable {C : Type} [Field C] [IsAlgClosed C] {l q : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l]

/-- **Lemma 3.6** (`norm:rigid`): let `a, b ≠ 0` in `Ω` be such that `σf/f = γ a^e/a^{e'}` with `f ∈ Ω^×`,
`γ ∈ C^×` forces `e = e'` (condition (K1) for a site compared with itself). Every nonzero fraction `S` of additive
polynomials over `Ω` with `S L_0 = L_0 σS`, `L_0 = a + bτ`, is a constant of `F_ℓ^×`. -/
theorem rigidity_of_fractions (w : Setup C q) {a b : O C} (ha : a ≠ 0) (hb : b ≠ 0)
    (K1 : ∀ f : O C, f ≠ 0 → ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ, w.world.σ f / f = w.world.c γ * (a ^ r / a ^ s) → r = s)
    (S : AddFrac l (O C)) (hS : S ≠ 0)
    (e : S * ofPoly (scalarOperator a b) = ofPoly (scalarOperator a b) * twistFrac w.world.σ S) :
    ∃ γ : ZMod l, γ ≠ 0 ∧ S = ofPoly (constant (w.world.c (algebraMap (ZMod l) C γ))) := by
  obtain ⟨P, Q, hP, rfl⟩ := exists_fraction S
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hS (by rw [map_zero, mul_zero])
  have test : Test w.σ a := fun f hf r s h => K1 f hf 1 one_ne_zero r s (by
    rw [map_one, one_mul]
    exact h)
  have comm := commutes_of_fraction w.world.σ hP e
  rw [scalarOperator_val] at comm
  obtain ⟨γ, hγ, h⟩ := lemma36 w ha hb test P.2 Q.2 (AddPoly.val_ne_zero hP) (AddPoly.val_ne_zero hQ) comm
  refine ⟨γ, hγ, ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (ofPoly_ne_zero hP), ← map_mul]
  exact congrArg _ (Subtype.ext h)

/-- **Lemma 3.6 at a site `(c, m)`**, under the printed local conditions with `a, b ≠ 0`. -/
theorem rigidity_at_site {I : Type} {G : I → Type} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {t : II106.Data l q I G} {w : Setup C q} {ν : Valuation (E C) Γ} (H : Joint.PrintedK t w ν)
    (hab : Joint.WeightsNonzero t w) (i : I) {m : ℕ} (hm : II106.valid l q m)
    (S : AddFrac l (O C)) (hS : S ≠ 0)
    (e : S * ofPoly (scalarOperator (weightAt w.world m (t.A i)) (weightAt w.world m (t.B i))) =
      ofPoly (scalarOperator (weightAt w.world m (t.A i)) (weightAt w.world m (t.B i))) *
        twistFrac w.world.σ S) :
    ∃ γ : ZMod l, γ ≠ 0 ∧ S = ofPoly (constant (w.world.c (algebraMap (ZMod l) C γ))) :=
  rigidity_of_fractions w (hab i m hm).1 (hab i m hm).2
    (fun f hf γ hγ r s h => (H.K1 i m i m hm hm f hf γ hγ r s h).1) S hS e

end Rigidity

end CandidateII.Local
