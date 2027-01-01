import RayAuxiliaryFieldForm
import RayActualFormalMonomials

/-! Fix the coefficient field after the branch and the numerical
relation have been chosen, and before the auxiliary degrees. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem rayActualAuxiliaryFieldData {I Y J : Type} [Fintype Y] [DecidableEq Y]
    (F : IntermediateField ℚ K) (finite : FiniteDimensional ℚ F)
    (τ : Y → K) (g i : Matrix Y Y K) (hgi : g*i = 1) (hig : i*g = 1)
    (N : ℕ → Matrix Y Y F) (D : ℕ → F) (Q B : ℝ) (e : ℕ)
    (factors : ∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ ∀ i j, IsIntegral ℤ (D t * N t i j))
    (depth : ℕ → ℕ → Prop)
    (bounds : ∀ t T : ℕ, depth t T → ∀ σ : F →ₐ[ℚ] ℂ,
      ‖σ (D t)‖ ≤ B*(Q^T)^e ∧ ∀ i j, ‖σ (D t * N t i j)‖ ≤ B*(Q^T)^e)
    (coord : J → I) (x : J → Series) (rat : ∀ j, rationalCoefficients (x j)) (mon : Y → J →₀ ℕ) :
    ∃ (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L)
      (g' i' : Matrix Y Y L) (rows : ℕ → Matrix Y Y L) (D' : ℕ → L)
      (FF : MvPowerSeries I (MvPolynomial (Y × Y) L)),
      g'.map L.subtype = g ∧ i'.map L.subtype = i ∧ g'*i' = 1 ∧ i'*g' = 1 ∧
      (∀ a, (MvPowerSeries.coeff a FF).totalDegree ≤ 1) ∧
      MvPowerSeries.map (MvPolynomial.map L.subtype) FF =
        rayFormalAuxiliaryForm τ (fun j => ∏ s ∈ (mon j).support,
          (rayCoordinateSeries (coord s) (x s))^mon j s) ∧
      (∀ t, (rows t).map (embed.comp L.subtype) = (N t).map (embed.comp F.subtype)) ∧
      (∀ t, D' t ≠ 0 ∧ IsIntegral ℤ (D' t) ∧ ∀ i j, IsIntegral ℤ (D' t * rows t i j)) ∧
      ∀ t T : ℕ, depth t T → ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (D' t)‖ ≤ B*(Q^T)^e ∧
        ∀ i j, ‖σ (D' t * rows t i j)‖ ≤ B*(Q^T)^e := by
  let data : Y ⊕ ((Y × Y) ⊕ (Y × Y)) → K :=
    Sum.elim τ (Sum.elim (fun p => g p.1 p.2) (fun p => i p.1 p.2))
  obtain ⟨L, finiteL, le, contains⟩ := rayNumberField_include F finite data
  let τ' (j : Y) : L := ⟨τ j, contains (Sum.inl j)⟩
  let g' : Matrix Y Y L := fun a b => ⟨g a b, contains (Sum.inr (Sum.inl (a,b)))⟩
  let i' : Matrix Y Y L := fun a b => ⟨i a b, contains (Sum.inr (Sum.inr (a,b)))⟩
  let incl := IntermediateField.inclusion le
  let rows t := (N t).map incl
  let D' t := incl (D t)
  obtain ⟨FF, linear, form⟩ := rayFormalMonomialAuxiliary_overField L coord x rat mon τ'
  have mapG : g'.map L.subtype = g := rfl
  have mapI : i'.map L.subtype = i := rfl
  have inj : Function.Injective (L.subtype.mapMatrix : Matrix Y Y L →+* Matrix Y Y K) := by
    intro a b eq
    apply Matrix.ext
    intro i j
    apply Subtype.val_injective
    exact congrFun (congrFun eq i) j
  have prodGi : g'*i' = 1 := by
    apply inj
    rw [map_mul, map_one]
    exact hgi
  have prodIg : i'*g' = 1 := by
    apply inj
    rw [map_mul, map_one]
    exact hig
  refine ⟨L, finiteL, g', i', rows, D', FF, mapG, mapI, prodGi, prodIg, linear, form,
    fun _ => rfl, ?_, ?_⟩
  · intro t
    obtain ⟨nonzero, integer, prod⟩ := factors t
    refine ⟨(map_ne_zero incl).mpr nonzero, integer.map incl, ?_⟩
    intro u v
    change IsIntegral ℤ (incl (D t) * incl (N t u v))
    rw [← map_mul]
    exact (prod u v).map incl
  · intro t T valid σ
    have old := bounds t T valid (σ.comp incl)
    refine ⟨old.1, ?_⟩
    intro u v
    change ‖σ (incl (D t) * incl (N t u v))‖ ≤ _
    rw [← map_mul]
    exact old.2 u v

end ArticleI.Manuscript
