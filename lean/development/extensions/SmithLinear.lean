import Mathlib

/-!
# Linear rank of truncated Smith blocks

Coefficients are indexed by degrees strictly below n. Multiplication by
u^(e i) modulo u^n on block i factors through its first n - e i coefficients.
This proves the image dimension over the ground field, also after invertible
linear changes on both sides. No existence of a Smith decomposition is used.
-/

set_option autoImplicit false

namespace BetaII.SmithLinear

variable (K : Type*) [Field K] {ι : Type*} (n : ℕ) (e : ι → ℕ)

/-- Forget the input coefficients killed by truncation. -/
def project : (ι → Fin n → K) →ₗ[K] (∀ i, Fin (n - e i) → K) where
  toFun x i j := x i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_surjective : Function.Surjective (project K n e) := by
  intro y
  refine ⟨fun i j => if h : j.val < n - e i then y i ⟨j.val, h⟩ else 0, ?_⟩
  funext i j
  change (if h : j.val < n - e i then y i ⟨j.val, h⟩ else 0) = y i j
  rw [dite_eq_left j.isLt]

/-- Insert the surviving coefficients starting at degree e i in block i. -/
def embed : (∀ i, Fin (n - e i) → K) →ₗ[K] (ι → Fin n → K) where
  toFun y i j :=
    if h : e i ≤ j.val then y i ⟨j.val - e i, by omega⟩ else 0
  map_add' y z := by
    funext i j
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c y := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

/-- Reading degree e i + k recovers the original coefficient k. -/
theorem embed_read (y : ∀ i, Fin (n - e i) → K) (i : ι) (k : Fin (n - e i)) :
    embed K n e y i ⟨e i + k.val, by omega⟩ = y i k := by
  change (if h : e i ≤ e i + k.val then
    y i ⟨e i + k.val - e i, by omega⟩ else 0) = y i k
  rw [dite_eq_left (Nat.le_add_right _ _)]
  exact congrArg (y i) (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem embed_injective : Function.Injective (embed K n e) := by
  intro y z h
  funext i k
  rw [← embed_read K n e y i k, ← embed_read K n e z i k, h]

/-- Block diagonal multiplication by powers of u on truncated coefficients. -/
def shift : (ι → Fin n → K) →ₗ[K] (ι → Fin n → K) :=
  (embed K n e).comp (project K n e)

/-- Explicit coefficient rule, including the zero block when e i ≥ n. -/
theorem shift_apply (x : ι → Fin n → K) (i : ι) (j : Fin n) :
    shift K n e x i j =
      if h : e i ≤ j.val then x i ⟨j.val - e i, by omega⟩ else 0 := by
  rfl

/-- The rank is the sum of the lengths of the surviving coefficient lists. -/
theorem finrank_shift [Fintype ι] :
    Module.finrank K (LinearMap.range (shift K n e)) = ∑ i, (n - e i) := by
  have hp := LinearMap.range_eq_top_of_surjective _ (project_surjective K n e)
  unfold shift
  rw [LinearMap.range_comp_of_range_eq_top _ hp,
      LinearMap.finrank_range_of_inj (embed_injective K n e),
      Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin]

section Changes

variable {K} {U V W Z : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- Invertible changes of input and output coordinates preserve image dimension. -/
theorem finrank_changes (f : V →ₗ[K] W) (a : U ≃ₗ[K] V) (b : W ≃ₗ[K] Z) :
    Module.finrank K (LinearMap.range (b.toLinearMap.comp (f.comp a.toLinearMap))) =
      Module.finrank K (LinearMap.range f) := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top f a.range]
  exact LinearEquiv.finrank_map_eq b (LinearMap.range f)

end Changes

/-- Rank formula for the diagonal in arbitrary linear coordinates. -/
theorem finrank_shift_changes [Fintype ι]
    (a b : (ι → Fin n → K) ≃ₗ[K] (ι → Fin n → K)) :
    Module.finrank K (LinearMap.range
      (b.toLinearMap.comp ((shift K n e).comp a.toLinearMap))) =
      ∑ i, (n - e i) := by
  rw [finrank_changes, finrank_shift]

end BetaII.SmithLinear
