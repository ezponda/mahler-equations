import ArticleOne.I4DescensoMark
import ArticleOne.I4DescensoRotationAlgebraic

namespace I4Descenso.Rotation
open NumberField PowerSeries
open scoped ComplexConjugate
noncomputable section

variable {F I : Type*} [Field F]

def IndependenceFor (W : Set (PowerSeries F)) (σ : F →+* ℂ) (z : ℂ) : Prop :=
  ∀ f : I → PowerSeries F, (∀ i, f i ∈ W) →
    LinearIndependent F (fun i => cl (f i)) →
    independentAt σ (fun i => evalSeries σ (f i) z)

theorem transport {W : Set (PowerSeries F)} {σ φ : F →+* ℂ} {z w : ℂ}
    (τ : F ≃+* F) (a : F) (an : a ≠ 0) (coefficients : σ.comp τ.toRingHom = φ)
    (argument : z = σ a*w)
    (maps : ∀ {g}, g ∈ W → PowerSeries.map τ.toRingHom g ∈ W)
    (rotates : ∀ {g}, g ∈ W → rescale a⁻¹ g ∈ W)
    (source : IndependenceFor (I := I) W σ z) :
    IndependenceFor (I := I) W φ w := by
  intro f mem classes
  let G := fun i => rescale a⁻¹ (PowerSeries.map τ.toRingHom (f i))
  have gclasses : LinearIndependent F (fun i => cl (G i)) :=
    rescaleIndependent _ (inv_ne_zero an) _ (mapIndependent τ f classes)
  have ind := source G (fun i => rotates (maps (mem i))) gclasses
  apply (independentAt_coefficients σ τ _).mpr at ind
  rw [coefficients] at ind
  have values (i) : evalSeries σ (G i) z = evalSeries φ (f i) w := by
    have nonzero : σ a ≠ 0 := (map_ne_zero σ).mpr an
    have scaled : σ a⁻¹ * z = w := by
      rw [argument,map_inv₀,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]
    unfold G; rw [evalSeries_rescale,scaled,evalSeries_map,coefficients]
  simpa only [values] using ind

variable {K : Type*} [Field K] [NumberField K]
variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

/-- The arithmetic and evaluation transport needed in the return to the given embedding.
Closure of the operator space and the common-place result are separate hypotheses. -/
theorem markedTransport (j : K →+* F) (α : K) (e : ℕ)
    (ι σ : F →+* ℂ) (mark : Mark.Condition (ι.comp j) α e) (contract : ‖σ (j α)‖ < 1)
    (W : Set (PowerSeries F))
    (maps : ∀ (τ : F ≃+* F) {g}, g ∈ W → PowerSeries.map τ.toRingHom g ∈ W)
    (rotates : ∀ a : F, a^e = 1 → ∀ {g}, g ∈ W → rescale a g ∈ W)
    (source : IndependenceFor (I := I) W σ (σ (j α))) :
    IndependenceFor (I := I) W ι (ι (j α)) := by
  obtain ⟨ζ,root,image⟩ := mark.image (σ.comp j) contract
  obtain ⟨a,power,val⟩ := liftRotation σ mark.exponent_pos root
  have invRoot : (a⁻¹)^e = 1 := by rw [inv_pow,power,inv_one]
  have an : a ≠ 0 := by
    intro z
    rw [z,zero_pow mark.exponent_pos.ne'] at power
    exact zero_ne_one power
  rcases image with direct|conjugate
  · have eq : σ (j α) = σ a * ι (j α) := by simpa only [RingHom.comp_apply,val] using direct
    exact transport (relabel σ ι) a an (relabel_comp σ ι) eq (maps _)
      (rotates _ invRoot) source
  · let φ := (starRingEnd ℂ).comp ι
    have eq : σ (j α) = σ a * conj (ι (j α)) := by
      simpa only [RingHom.comp_apply,val] using conjugate
    have ind : IndependenceFor (I := I) W φ (conj (ι (j α))) :=
      transport (relabel σ φ) a an (relabel_comp σ φ) eq (maps _) (rotates _ invRoot) source
    intro f mem classes
    apply (independentAt_conjugate ι _).mp
    have h := ind f mem classes
    simpa only [φ,← evalSeries_conj] using h

end
end I4Descenso.Rotation
