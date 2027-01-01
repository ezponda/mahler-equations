import ArticleOne.I4BaseHouse
import ArticleOne.I4BaseTiny
import ArticleOne.I4DispersaMinor
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa
open scoped NumberField Classical
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] {a p : ℕ}

def nEmb (K : Type) [Field K] [NumberField K] := Fintype.card (K →ₐ[ℚ] ℂ)
def avoid (a : ℕ) (x : 𝓞 K) := a*(Algebra.norm ℤ x).natAbs

theorem houseBound (A : Matrix ι ι (𝓞 K)) (L : ℝ)
    (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ (A i j)‖ ≤ exp L) :
    ((Algebra.norm ℤ A.det).natAbs:ℝ) ≤
      exp (nEmb K * ((Fintype.card ι:ℝ)*(Fintype.card ι+L))) := by
  rw [normProd,Real.exp_nat_mul]
  have u (τ : K →ₐ[ℚ] ℂ) :
      ‖τ A.det‖ ≤ exp ((Fintype.card ι:ℝ)*(Fintype.card ι+L)) := by
    let r := τ.toRingHom.comp (algebraMap (𝓞 K) K)
    change ‖r A.det‖ ≤ _
    rw [RingHom.map_det]
    exact detHouse _ L (h τ)
  simpa [nEmb] using prod_le_prod₀ (s := univ) (fun τ _ => norm_nonneg (τ A.det))
    (fun τ _ => u τ)

structure Cleared (a : ℕ) (M : Matrix ι ι (Away K a)) (L : ℝ) where
  A : Matrix ι ι (𝓞 K)
  c : Away K a
  unit : IsUnit c
  lift : ∀ i j, c * M i j = algebraMap (𝓞 K) (Away K a) (A i j)
  bound : ∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ (A i j)‖ ≤ exp L

variable {M : Matrix ι ι (Away K a)} {L : ℝ}

theorem Cleared.det (w : Cleared a M L) :
    w.c ^ Fintype.card ι * M.det = algebraMap (𝓞 K) (Away K a) w.A.det := by
  rw [← Matrix.det_smul,RingHom.map_det]
  congr 1
  apply Matrix.ext
  exact w.lift

theorem Cleared.positive (w : Cleared a M L) (ha : 0 < a) (nz : M.det ≠ 0) :
    0 < avoid a w.A.det := by
  apply Nat.mul_pos ha
  apply Int.natAbs_pos.mpr
  rw [Algebra.norm_ne_zero_iff]
  intro e
  have t := w.det
  rw [e,map_zero] at t
  exact nz (((w.unit.pow _).mul_left_cancel (by rw [t,mul_zero])))

theorem Cleared.logBound (w : Cleared a M L) (ha : 0 < a) (nz : M.det ≠ 0) :
    log (avoid a w.A.det) ≤ log a + nEmb K*((Fintype.card ι:ℝ)*(Fintype.card ι+L)) := by
  have v := Nat.pos_of_mul_pos_left (w.positive ha nz)
  rw [avoid,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr v.ne')]
  exact add_le_add le_rfl ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr v)).mpr (houseBound _ L w.bound))

theorem Cleared.survive (w : Cleared a M L) (hp : p.Prime) (h : ¬ p ∣ avoid a w.A.det) :
    Nonempty (Residual K a p M.det) :=
  reduce hp (fun t => h (dvd_mul_of_dvd_left t _)) (fun t => h (dvd_mul_of_dvd_right t _)) w.det
end I4Base.Reduction
