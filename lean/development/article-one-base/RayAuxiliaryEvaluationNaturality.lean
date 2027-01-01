import RayActualAuxiliaryComparison

/-! The auxiliary polynomial has the same value over the coefficient
field and after applying the prescribed embedding. -/
namespace ArticleI.Manuscript

open MvPolynomial Filter
open scoped BigOperators

set_option autoImplicit false

theorem rayBidegreeEvaluation_map {L R Y Z : Type} [CommRing L] [CommRing R]
    (e : L →+* R) (P : MvPolynomial Y (MvPolynomial Z L)) (x : Y → L) (y : Z → L) :
    e (eval₂ (eval y) x P) =
      eval₂ (eval₂Hom e (fun z => e (y z))) (fun j => e (x j)) P := by
  rw [hom_eval₂]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro l
    simp [RingHom.comp_apply]
  · intro z
    simp [RingHom.comp_apply]

theorem rayReciprocalOrbitAuxiliary_exclude {L Y Z : Type} [Field L] [NumberField L] [Fintype Z]
    (b : ℕ) (hb : 2 ≤ b) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (e : ℕ)
    (q : Z → ℕ) (hq : ∀ i, 2 ≤ q i) (k : Z → ℕ → ℕ) (errorBound : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ errorBound)
    (gain : ℝ) (positive : 0 < gain) :
    ∃ a : ℕ, 0 < a ∧
      ∀ (P : MvPolynomial Y (MvPolynomial Z L)) (c : L), c ≠ 0 →
      ∀ m H : ℕ, 0 < H → m ≤ H → P.totalDegree ≤ m →
      (∀ u, (P.coeff u).totalDegree ≤ H) → (∀ u v, IsIntegral ℤ (c * (P.coeff u).coeff v)) →
      ∀ (x : ℕ → Y → L) (D : ℕ → L),
        (∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ (∀ i, IsIntegral ℤ (D t * x t i))) →
        (∀ (t T : ℕ), (∀ i, q i ^ k i t ≤ T) →
          ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (D t)‖ ≤ B * (A^T)^e ∧
            ∀ i, ‖σ (D t * x t i)‖ ≤ B * (A^T)^e) →
        ∀ (σ : L →ₐ[ℚ] ℂ) (W : Set ℕ) (K₀ slope growth : ℝ), 0 ≤ K₀ →
          let value (t : ℕ) :=
            eval₂ (eval₂Hom σ.toRingHom (fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t)))
              (fun j => σ (x t j)) P
          (∀ N : ℕ, ∃ t ≥ N, t ∈ W ∧ value t ≠ 0) →
          (∀ᶠ t : ℕ in atTop, t ∈ W →
            ‖value t‖ ≤ K₀ * Real.exp (growth * (t + 1) + slope - gain * (a*H : ℕ) * Real.exp t)) →
          False := by
  obtain ⟨cap, pos, T, scale⟩ := raySchedule_exponentialUpper q hq k errorBound error
  obtain ⟨a, ap, exclude⟩ := rayReciprocalAuxiliary_exclude (L := L) (Y := Y) (Z := Z)
    b hb A B hA hB e cap gain pos positive
  refine ⟨a, ap, ?_⟩
  intro P c cn m H hp mh matrix orbit coeff x D heights conj σ W K₀ slope growth nonneg
  dsimp only
  intro frequent upper
  let u (t : ℕ) (i : Z) := q i ^ k i t
  let y (t : ℕ) (i : Z) : L := (((b^(u t i) : ℕ) : L))⁻¹
  let value (t : ℕ) := eval₂ (eval₂Hom σ.toRingHom
    (fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t))) (fun j => σ (x t j)) P
  have coord (t : ℕ) (i : Z) : σ (y t i) = (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
    change σ.toRingHom ((((b^(u t i) : ℕ) : L))⁻¹) = _
    rw [map_inv₀, map_natCast, Nat.cast_pow, inv_pow]
  have same (t : ℕ) : σ (eval₂ (eval (y t)) (x t) P) = value t := by
    apply (rayBidegreeEvaluation_map σ.toRingHom P (x t) (y t)).trans
    have eq : (fun i => σ.toRingHom (y t i)) = fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := funext (coord t)
    rw [eq]
    rfl
  have hD (t : ℕ) := heights t
  apply exclude P c cn m H hp mh matrix orbit coeff T x u D (fun t => (scale t).2)
    (fun t i => (scale t).1 i) (fun t => ⟨(hD t).1, (hD t).2.1, (hD t).2.2, conj t (T t) (scale t).1⟩)
    σ W K₀ slope growth nonneg
  · intro N
    obtain ⟨t, htN, ht, nz⟩ := frequent N
    refine ⟨t, htN, ht, ?_⟩
    intro z
    have eq : value t = 0 := (same t).symm.trans ((congrArg σ z).trans (map_zero σ))
    exact nz eq
  · filter_upwards [upper] with t bound ht
    exact (show ‖σ (eval₂ (eval (y t)) (x t) P)‖ = ‖value t‖ from congrArg norm (same t)) ▸ bound ht

end ArticleI.Manuscript
