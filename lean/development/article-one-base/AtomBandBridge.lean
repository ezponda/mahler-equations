import RayRationalDescent
import WindowCandidateSlots

/-! Transporting independence of the actual mixed series to band rows. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet}

/-- The seed action carries the operator ray span into the kernel of
the corresponding series quotient. This includes polynomials. -/
theorem rayOperators_maps_zero (hs : PrimeSet S) {g : Series} (good : AllowedRHS g)
    {B : RowRing S} (inRay : B ∈ rayOperators S) :
    rayClass (operateRow hs B g) = 0 := by
  let L : RowRing S →ₗ[K] Classes ⧸ raySpace := rayClass.comp (operatorSeries hs g)
  change B ∈ LinearMap.ker L
  apply (Submodule.span_le.mpr ?_) inRay
  intro A h
  change rayClass (operateRow hs A g) = 0
  rcases h with ha|⟨P,rfl⟩
  · obtain ⟨u,c,N,D,hu,unit,eq⟩ := ha
    apply rayClass_of_direction hs u hu D unit (operateRow_zeroCoeff _ _ _)
    rw [operateRow_polynomial_mul,show ((alongDirection u D : MvPolynomial S K) : RowRing S) * A =
      ((rayMonomial S c * Polynomial.aeval (rayMonomial S u) N : MvPolynomial S K) : RowRing S) from eq,
      operateRow_polynomial hs _ good.1]
    exact allowedOp hs _ good
  · rw [operateRow_polynomial hs P good.1]
    have ar : applyOp S P g ∈ rational := (allowedOp hs P good).2.imp fun _ h => h.imp fun _ h => h.1
    have z : cl (applyOp S P g) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ar
    change raySpace.mkQ (cl (applyOp S P g)) = 0
    rw [z,map_zero]

/-- Independence of the Taylor series associated with the same seed
implies independence of their operator rows modulo ray decompositions. -/
theorem coefficientRows_independent (hs : PrimeSet S) {I : Type} [Fintype I]
    {g : Series} (good : AllowedRHS g) (B : I → RowRing S) (f : I → Series)
    (read : ∀ i, operateRow hs (B i) g = f i)
    (indep : LinearIndependent K (rayClass ∘ f)) :
    LinearIndependent K ((rayOperators S).mkQ ∘ B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero
  have eq : (rayOperators S).mkQ (∑ i, c i • B i) = 0 := by
    simpa only [map_sum,map_smul,Function.comp_apply] using zero
  have v := rayOperators_maps_zero hs good ((Submodule.Quotient.mk_eq_zero _).mp eq)
  have read' (i : I) : (rayClass.comp (operatorSeries hs g)) (B i) = rayClass (f i) := by
    change rayClass (operateRow hs (B i) g) = _
    rw [read i]
  change (rayClass.comp (operatorSeries hs g)) (∑ i, c i • B i) = 0 at v
  simp only [map_sum,map_smul,read'] at v
  exact Fintype.linearIndependent_iff.mp indep c v

/-- Exact witness for an inverse row of an allowed normalized equation.
The numerator may be any polynomial in the actual operator alphabet. -/
theorem coefficientRowOfEquation (hs : PrimeSet S) (D N : MvPolynomial S K)
    (unit : MvPolynomial.constantCoeff D = 1) {f g : Series} (good : AllowedRHS g)
    (zf : PowerSeries.constantCoeff f = 0) (eq : applyOp S D f = applyOp S N g) :
    ∃ B : RowRing S, RegularOperator S B ∧ operateRow hs B g = f := by
  have inv : IsUnit (D : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,unit]
    exact isUnit_one
  obtain ⟨d,hd⟩ := inv
  let B : RowRing S := ↑d⁻¹ * (N : RowRing S)
  have mul : (D : RowRing S) * B = (N : RowRing S) := by
    change (D : RowRing S) * (↑d⁻¹ * (N : RowRing S)) = _
    rw [← hd,← mul_assoc,d.mul_inv,one_mul]
  have zB := operateRow_zeroCoeff hs B g
  have nD : D ≠ 0 := by
    intro e
    simp [e] at unit
  refine ⟨B,⟨N,D,unit,mul⟩,?_⟩
  apply uniqueness hs nD (zB.trans zf.symm)
  rw [operateRow_polynomial_mul,mul,operateRow_polynomial hs _ good.1,eq]

end ArticleI.Manuscript
