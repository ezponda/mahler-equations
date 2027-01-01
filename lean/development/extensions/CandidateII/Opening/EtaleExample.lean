import CandidateII.Opening.Examples

/-!
# Two examples of Appendix A of Article II, in terms of rings

* `etale_example`: `Y ↦ Y + Y³` in characteristic three is étale, finite and not birational.
* `line_dimension`: under `(a, b) ↦ (a, ab)` the line `a = 0` has dimension one and its image dimension zero.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Opening
open Polynomial

section Etale

/-- The equation `T³ + T - X` of `Y` over `k[X]`, `X = Y + Y³`; its derivative is `1`. -/
def etalePair (k : Type*) [Field k] [CharP k 3] : StandardEtalePair k[X] where
  f := X ^ 3 + X - C X
  monic_f := by monicity!
  g := 1
  cond := by
    refine ⟨1, 0, 1, ?_⟩
    have three : ((3 : ℕ) : k[X]) = 0 := CharP.cast_eq_zero k[X] 3
    have d : derivative (X ^ 3 + X - C X : k[X][X]) = 1 := by
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C, three, C_0, zero_mul, zero_add,
        sub_zero]
    rw [d, mul_one, mul_zero, add_zero, one_pow]

variable {k : Type*} [Field k] [CharP k 3]

/-- A `k[X]`-algebra isomorphic to `k[Y]` in which `X` acts as `Y + Y³` has the standard étale presentation `T³ + T = X`. -/
theorem etale_of_equiv {S : Type*} [CommRing S] [Algebra k[X] S] (σ : k[X] ≃+* S)
    (h : ∀ p, algebraMap k[X] S p = σ (p.comp (X + X ^ 3))) : Algebra.Etale k[X] S := by
  let P := etalePair k
  have has : P.HasMap (σ X) := by
    constructor
    · change aeval (σ X) (X ^ 3 + X - C X : k[X][X]) = 0
      rw [map_sub, map_add, map_pow, aeval_X, aeval_C, h, X_comp, map_add, map_pow]
      ring
    · change IsUnit (aeval (σ X) (1 : k[X][X]))
      rw [map_one]
      exact isUnit_one
  have rel : P.X + P.X ^ 3 = algebraMap k[X] P.Ring X := by
    have e : aeval P.X (X ^ 3 + X - C X : k[X][X]) = 0 := P.hasMap_X.1
    rw [map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero] at e
    rw [← e, add_comm]
  let ψ : k[X] →+* P.Ring := eval₂RingHom ((algebraMap k[X] P.Ring).comp C) P.X
  have ψX : ψ X = P.X := eval₂_X _ _
  have ψC (c : k) : ψ (C c) = algebraMap k[X] P.Ring (C c) := eval₂_C _ _
  have ψφ : ψ.comp (compRingHom (X + X ^ 3)) = algebraMap k[X] P.Ring := by
    refine ringHom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, coe_compRingHom_apply, C_comp, ψC]
    · rw [RingHom.comp_apply, coe_compRingHom_apply, X_comp, map_add, map_pow, ψX, rel]
  let Ψ : S →ₐ[k[X]] P.Ring :=
    { ψ.comp σ.symm.toRingHom with
      commutes' := fun p => by
        change ψ (σ.symm (algebraMap k[X] S p)) = _
        rw [h, σ.symm_apply_apply]
        exact RingHom.congr_fun ψφ p }
  have left : Ψ.comp (P.lift (σ X) has) = AlgHom.id k[X] P.Ring := by
    ext
    rw [AlgHom.comp_apply, P.lift_X]
    change ψ (σ.symm (σ X)) = P.X
    rw [σ.symm_apply_apply, ψX]
  have right : ((P.lift (σ X) has).toRingHom.comp ψ) = σ.toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · change P.lift (σ X) has (ψ (C c)) = σ (C c)
      rw [ψC, AlgHom.commutes, h, C_comp]
    · change P.lift (σ X) has (ψ X) = σ X
      rw [ψX, P.lift_X]
  have bij : Function.Bijective (P.lift (σ X) has) := by
    refine ⟨Function.LeftInverse.injective (g := Ψ) fun x => AlgHom.congr_fun left x, fun s => ?_⟩
    obtain ⟨p, rfl⟩ := σ.surjective s
    exact ⟨ψ p, RingHom.congr_fun right p⟩
  have : Algebra.IsStandardEtale k[X] S := ⟨⟨{ P with x := σ X, hasMap := has, lift_bijective := bij }⟩⟩
  infer_instance

/-- **Article II, Appendix A (`mult`), introduction**: "Such a map need not be birational, … This can occur even for étale maps such
as `Y ↦ Y + Y³` in characteristic three". The homomorphism `k[X] → k[Y]`, `X ↦ Y + Y³`, is étale and finite, and `Y` is not a
rational function `A/B` of `Y + Y³`. Uses: none. -/
theorem etale_example (k : Type*) [Field k] [CharP k 3] :
    let φ : k[X] := X + X ^ 3
    (compRingHom φ).Etale ∧ (compRingHom φ).Finite ∧ ∀ A B : k[X], B ≠ 0 → A.comp φ ≠ X * B.comp φ := by
  refine ⟨?_, (etale_not_birational k).2⟩
  exact @etale_of_equiv k _ _ k[X] _ (compRingHom (X + X ^ 3)).toAlgebra (RingEquiv.refl _) fun p => rfl

end Etale

section Line
variable (F : Type*) [Field F]

/-- The homomorphism of coordinate rings of `(a, b) ↦ (a, ab)`: `a ↦ a`, `b ↦ ab`, with `a = X 0`, `b = X 1`. -/
def planeMap : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]

/-- The ideal of the line `a = 0`. -/
def lineIdeal : Ideal (MvPolynomial (Fin 2) F) := Ideal.span {MvPolynomial.X 0}

/-- The restriction to the line `a = 0`, with coordinate `b`. -/
def lineRestriction : MvPolynomial (Fin 2) F →ₐ[F] F[X] := MvPolynomial.aeval ![0, X]

theorem ker_lineRestriction : RingHom.ker (lineRestriction F) = lineIdeal F := by
  apply le_antisymm
  · intro p hp
    have e : ((Ideal.Quotient.mkₐ F (lineIdeal F)).comp (aeval (MvPolynomial.X 1))).comp (lineRestriction F) =
        Ideal.Quotient.mkₐ F (lineIdeal F) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · have z : Ideal.Quotient.mkₐ F (lineIdeal F) (MvPolynomial.X 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp [lineRestriction, z]
      · simp [lineRestriction]
    have h := AlgHom.congr_fun e p
    rw [AlgHom.comp_apply, (RingHom.mem_ker).mp hp, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · refine Ideal.span_le.mpr ?_
    rintro _ rfl
    change lineRestriction F (MvPolynomial.X 0) = 0
    simp [lineRestriction]

/-- **Article II, Appendix A (`mult`), proof of the comparison of degrees**: "On fibre coordinates `a, b`, the map
`(a, b) ↦ (a, ab)`, which contracts the line `a = 0`, shows that generic finiteness alone would not suffice." In coordinate rings:
after inversion of `a` the homomorphism `a ↦ a`, `b ↦ ab` is surjective; the line `a = 0` has dimension one; the ideal of the closure
of its image is the ideal of the origin, of dimension zero. The statement on points is `contracted_line`. Uses: none. -/
theorem line_dimension :
    (∀ p, ∃ n : ℕ, ∃ q, planeMap F q = MvPolynomial.X 0 ^ n * p) ∧
    ringKrullDim (MvPolynomial (Fin 2) F ⧸ lineIdeal F) = 1 ∧
    (lineIdeal F).comap (planeMap F) = RingHom.ker (MvPolynomial.constantCoeff (R := F) (σ := Fin 2)) ∧
    ringKrullDim (MvPolynomial (Fin 2) F ⧸ (lineIdeal F).comap (planeMap F)) = 0 := by
  have point : (lineIdeal F).comap (planeMap F) = RingHom.ker (MvPolynomial.constantCoeff (R := F) (σ := Fin 2)) := by
    have e : ((lineRestriction F).comp (planeMap F)) = (Algebra.ofId F F[X]).comp (MvPolynomial.aeval 0) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [lineRestriction, planeMap]
    ext p
    rw [← ker_lineRestriction, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← AlgHom.comp_apply, e, AlgHom.comp_apply,
      MvPolynomial.aeval_zero]
    exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F F[X])
  refine ⟨fun p => ?_, ?_, point, ?_⟩
  · induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, MvPolynomial.C c, by simp [planeMap]⟩
    | add p q hp hq =>
      obtain ⟨n, a, ha⟩ := hp
      obtain ⟨m, b, hb⟩ := hq
      refine ⟨n + m, MvPolynomial.X 0 ^ m * a + MvPolynomial.X 0 ^ n * b, ?_⟩
      have x : planeMap F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [planeMap]
      rw [map_add, map_mul, map_mul, map_pow, map_pow, x, ha, hb]
      ring
    | mul_X p i hp =>
      obtain ⟨n, a, ha⟩ := hp
      have x : planeMap F (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [planeMap]
      have y : planeMap F (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [planeMap]
      fin_cases i
      · exact ⟨n, a * MvPolynomial.X 0, by rw [map_mul, ha, x, mul_assoc]; rfl⟩
      · refine ⟨n + 1, a * MvPolynomial.X 1, ?_⟩
        rw [map_mul, ha, y]
        change _ = MvPolynomial.X 0 ^ (n + 1) * (p * MvPolynomial.X 1)
        ring
  · have surj : Function.Surjective (lineRestriction F) := fun p =>
      ⟨aeval (MvPolynomial.X 1) p, by
        rw [← AlgHom.comp_apply, show (lineRestriction F).comp (aeval (MvPolynomial.X 1)) = AlgHom.id F F[X] by
          ext; simp [lineRestriction]]
        rfl⟩
    rw [← ker_lineRestriction, ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective surj).toRingEquiv,
      ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  · have surj : Function.Surjective (MvPolynomial.constantCoeff (R := F) (σ := Fin 2)) := fun c =>
      ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C _ c⟩
    rw [point, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective surj), ringKrullDim_eq_zero_of_field]

end Line

end CandidateII.Opening
