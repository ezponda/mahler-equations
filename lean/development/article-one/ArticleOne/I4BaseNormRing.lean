import ArticleOne.I4BaseNorm
noncomputable section
namespace I4Base.Norm
open ArticleI
open scoped Classical
variable {σ R T ι : Type} [DecidableEq σ] [Fintype σ] [CommRing R] [CommRing T]

theorem mapSlice {G : Type} [DecidableEq G] (χ : (σ →₀ ℕ) → G) (r : G)
    (f : R →+* T) (D : MvPolynomial σ R) :
    MvPolynomial.map f (slice χ r D) = slice χ r (MvPolynomial.map f D) := by
  ext a
  rw [MvPolynomial.coeff_map,sliceCoeff,sliceCoeff,MvPolynomial.coeff_map]
  split <;> simp

theorem mapDen (b : ℕ) [NeZero b] (f : R →+* T) (D : MvPolynomial σ R) :
    MvPolynomial.map f (den b D) = den b (MvPolynomial.map f D) := by
  unfold den
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  simp [mat,mapSlice]

theorem mapNum (b : ℕ) [NeZero b] (f : R →+* T) (D N : MvPolynomial σ R) :
    MvPolynomial.map f (num b D N) = num b (MvPolynomial.map f D) (MvPolynomial.map f N) := by
  unfold num liftNum
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  by_cases e : j = 0
  · subst j; simp
  · simp [Matrix.updateCol_ne e,mat,mapSlice]

theorem integralSeries (f : R →+* T) (D : MvPolynomial σ R) (hd : D.coeff 0 = 1)
    (N : ι → MvPolynomial σ R) (B : ι → MvPowerSeries σ T)
    (h : ∀ i, (MvPolynomial.map f D : MvPowerSeries σ T)*B i = MvPolynomial.map f (N i)) :
    ∃ C : ι → MvPowerSeries σ R, ∀ i, (D : MvPowerSeries σ R)*C i = N i ∧
      MvPowerSeries.map f (C i) = B i := by
  have u : IsUnit (D : MvPowerSeries σ R) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe,hd]
    exact isUnit_one
  have m (A : MvPolynomial σ R) : MvPowerSeries.map f (A : MvPowerSeries σ R) =
      (MvPolynomial.map f A : MvPowerSeries σ T) := by
    ext a
    simp [MvPowerSeries.coeff_map,MvPolynomial.coeff_map,MvPolynomial.coeff_coe]
  refine ⟨fun i => (↑(u.unit⁻¹) : MvPowerSeries σ R)*N i,fun i => ?_⟩
  have e : (D : MvPowerSeries σ R)*(↑(u.unit⁻¹)*N i) = N i := by
    rw [← mul_assoc,show (D : MvPowerSeries σ R) * ↑(u.unit⁻¹) = 1 from Units.mul_inv u.unit,one_mul]
  refine ⟨e,?_⟩
  apply (u.map (MvPowerSeries.map f)).mul_left_cancel
  dsimp only
  rw [← map_mul,e,m,m,h]
end I4Base.Norm
