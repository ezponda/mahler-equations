import WindowSeedFibres

/-! Exact Taylor-index support of the integral seed labels. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical

theorem IntegralSeedLabel.conductor_pos (l : IntegralSeedLabel) : 0 < l.conductor := by
  cases l with
  | impulse => decide
  | periodic f hp _ _ => exact hp

theorem IntegralSeedLabel.impulseCoefficients (n : ℕ) :
    PowerSeries.coeff n IntegralSeedLabel.impulse.series = if n = 1 then 1 else 0 := by
  change PowerSeries.coeff n (basisSeed none) = _
  rw [basisSeed,seedSequence,impulseSeed,PowerSeries.coeff_X]

theorem IntegralSeedLabel.nonzeroCoprime (l : IntegralSeedLabel) {n : ℕ}
    (nz : PowerSeries.coeff n l.series ≠ 0) : n.Coprime l.conductor := by
  cases l with
  | impulse => exact Nat.coprime_one_right n
  | periodic f fp k col =>
    let : NeZero f := ⟨fp.ne'⟩
    change PowerSeries.coeff n (periodicSeed f k ((chosenSeeds f).v col)) ≠ 0 at nz
    rw [periodicCoeff,zeroExtension] at nz
    by_contra no
    have hu : ¬ IsUnit (n : ZMod f) := fun h => no ((ZMod.isUnit_iff_coprime n f).mp h)
    apply nz
    simp [hu]

/-- Every nonzero contribution of a dilated seed determines a positive
Taylor index and the exact product of indices used by the matching. -/
theorem IntegralSeedLabel.nonzeroDilatedDegree (l : IntegralSeedLabel) {n s : ℕ}
    (_sp : 0 < s) (nz : PowerSeries.coeff n (V s l.series) ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ n = t*s ∧ PowerSeries.coeff t l.series ≠ 0 ∧
      t.Coprime l.conductor ∧ (l = .impulse → t = 1) := by
  rw [V,PowerSeries.coeff_mk] at nz
  have div : s ∣ n := by
    by_contra h
    simp [h] at nz
  rw [if_pos div] at nz
  have eq : n = (n/s)*s := by rw [mul_comm,Nat.mul_div_cancel' div]
  have pos : 0 < n/s := Nat.pos_of_ne_zero (fun z => by
    rw [z,PowerSeries.coeff_zero_eq_constantCoeff_apply,l.allowed.1] at nz
    exact nz rfl)
  refine ⟨_,pos,eq,nz,l.nonzeroCoprime nz,?_⟩
  intro h
  subst l
  rw [impulseCoefficients] at nz
  by_contra z
  exact nz (if_neg z)

/-- The chosen index evaluates to the expected undilated coefficient. -/
theorem coeffDilatedSeedMul (l : IntegralSeedLabel) {t s : ℕ} (sp : 0 < s) :
    PowerSeries.coeff (t*s) (V s l.series) = PowerSeries.coeff t l.series := by
  rw [V,PowerSeries.coeff_mk,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ sp]

end ArticleI.Manuscript
