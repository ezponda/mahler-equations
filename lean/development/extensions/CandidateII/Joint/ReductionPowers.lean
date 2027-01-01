import Core.Ghost118
import Core.Place119
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Reduction at the labels `m ℓ^s`

Article II, Section 3.2 (`norm:paramsec`): `R_ȷ` has residue field `𝔽_ℓ`, so `f(x) ↦ f(x^ℓ)` on `R_ȷ⟦x⟧` reduces to
Frobenius. Hence the reduction of `f(x^(m ℓ^s))` is the power `ℓ^s` of the reduction of `f(x^m)`.

* `expand_prime_pow`: the identity over `𝔽_ℓ`, for power series.
* `reduction_at_label`: the statement for `R_ȷ` (`II119.base`), with reductions in any field of characteristic `ℓ`.
* `expand_eq_pow_iff`: over a field `k` of characteristic `ℓ`, substitution is the `ℓ`-th power exactly when every
  element of `k` is fixed by Frobenius. `larger_residue_field`: it fails for the field with four elements, as the text
  says for a larger residue field.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint
open PowerSeries

variable {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- Over a field of characteristic `ℓ`, `F(x^ℓ) = F(x)^ℓ` for all power series exactly when Frobenius is trivial. -/
theorem expand_eq_pow_iff {k : Type} [Field k] [CharP k ℓ] :
    (∀ F : PowerSeries k, expand ℓ hp.out.ne_zero F = F ^ ℓ) ↔ ∀ c : k, c ^ ℓ = c := by
  constructor
  · intro h c
    have h1 := h (C c)
    rw [expand_C, ← map_pow] at h1
    exact (PowerSeries.C_injective h1).symm
  · intro h F
    have e : frobenius k ℓ = RingHom.id k := by
      ext c
      exact h c
    have h1 := PowerSeries.map_frobenius_expand ℓ hp.out.ne_zero (f := F)
    rwa [e, PowerSeries.map_id] at h1

theorem expand_prime_pow (F : PowerSeries (ZMod ℓ)) (s : ℕ) :
    expand (ℓ ^ s) (pow_ne_zero s hp.out.ne_zero) F = F ^ ℓ ^ s := by
  induction s with
  | zero =>
    ext n
    simp
  | succ s ih =>
    have h1 := expand_eq_pow_iff.mpr (ZMod.pow_card (p := ℓ))
    have h2 := PowerSeries.expand_mul (ℓ ^ s) (pow_ne_zero s hp.out.ne_zero) ℓ hp.out.ne_zero F
    have h3 : expand (ℓ ^ (s + 1)) (pow_ne_zero (s + 1) hp.out.ne_zero) F =
        expand (ℓ ^ s * ℓ) (mul_ne_zero (pow_ne_zero s hp.out.ne_zero) hp.out.ne_zero) F := rfl
    rw [h3, h2, h1 F, map_pow, ih, ← pow_mul, pow_succ]

variable {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[ℓ] L] (j : K →+* L)

/-- The reduction `R_ȷ⟦x⟧ → k⟦x⟧`, for a field `k` of characteristic `ℓ`. -/
def reductionMap (k : Type) [Field k] [Algebra (ZMod ℓ) k] :
    PowerSeries (II119.base ℓ j) →+* PowerSeries k :=
  PowerSeries.map ((algebraMap (ZMod ℓ) k).comp (II119.residue ℓ j))

/-- **The reduction of `f(x^(m ℓ^s))` is the power `ℓ^s` of the reduction of `f(x^m)`**, for `f ∈ R_ȷ⟦x⟧`. -/
theorem reduction_at_label (k : Type) [Field k] [Algebra (ZMod ℓ) k] (f : PowerSeries (II119.base ℓ j))
    {m : ℕ} (hm : m ≠ 0) (s : ℕ) :
    reductionMap j k (expand (m * ℓ ^ s) (mul_ne_zero hm (pow_ne_zero s hp.out.ne_zero)) f) =
      reductionMap j k (expand m hm f) ^ ℓ ^ s := by
  have h1 (F : PowerSeries (II119.base ℓ j)) : reductionMap j k F =
      PowerSeries.map (algebraMap (ZMod ℓ) k) (PowerSeries.map (II119.residue ℓ j) F) := by
    ext n
    simp [reductionMap]
  have h2 (F : PowerSeries (II119.base ℓ j)) : reductionMap j k (expand m hm F) =
      expand m hm (reductionMap j k F) := PowerSeries.map_expand m hm _ F
  have h3 : reductionMap j k (expand (ℓ ^ s) (pow_ne_zero s hp.out.ne_zero) f) = reductionMap j k f ^ ℓ ^ s := by
    rw [h1, h1 f, PowerSeries.map_expand, expand_prime_pow, map_pow]
  rw [PowerSeries.expand_mul m hm (ℓ ^ s) (pow_ne_zero s hp.out.ne_zero), h2 (expand (ℓ ^ s) _ f), h2 f, h3,
    map_pow]

/-- With a larger residue field the substitution does not reduce to Frobenius: `GF(4)`. -/
theorem larger_residue_field :
    ¬ ∀ F : PowerSeries (GaloisField 2 2), expand 2 two_ne_zero F = F ^ 2 := by
  intro h
  have h1 : ∀ c : GaloisField 2 2, c ^ 2 = c := expand_eq_pow_iff.mp h
  have h2 : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by decide)]
    norm_num
  have h3 : (Set.univ : Set (GaloisField 2 2)) ⊆ {0, 1} := by
    intro c _
    have h4 : c * (c - 1) = 0 := by linear_combination h1 c
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.mp h5)
  have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
  rw [Set.ncard_univ, h2, Set.ncard_pair zero_ne_one] at h4
  omega

end CandidateII.Joint
