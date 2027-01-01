import Core.Bridge161
import Core.Jump161
noncomputable section
namespace II161
open II150 II119 II159 MvPolynomial
attribute [local instance] II118.psZero
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {s : Columns l j G} {i : Fin s.count}
    {C : Type} [Field C] [Algebra (ZMod l) C]

def atSite (C : Type) [Field C] (l : ℕ) [Fact l.Prime] [Algebra (ZMod l) C]
    [NormedAlgebra ℚ_[l] L] (j : K →+* L) (m : ℕ) (p : Polynomial (base l j)) : RatFunc C :=
  (p.map (redCoeffs l j C)).eval₂ RatFunc.C (RatFunc.X^m)

private theorem valSite (m : ℕ) (hm : m ≠ 0) (p : Polynomial (base l j)) :
    II155.rf C (atSite C l j m p) =
      II155.ps C ((redLift l j C (PowerSeries.expand m hm p.toPowerSeries)).coeff 0) := by
  have x := II155.inc_X C
  have c := II155.inc_C C
  rw [II155.inc_base] at x
  simp only [II155.inc_base] at c
  rw [redExpand]
  have e := II118.seriesGhost l (residue l j) (fun u => (ker l j u).mp)
    ZMod.pow_card p.toPowerSeries 0
  simp [II118.formula,II118.lowerSum] at e
  simp only [redLift,WittVector.map_coeff,RingHom.comp_apply]
  rw [e]
  simp only [II118.expandRing,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  clear e
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [atSite,Polynomial.map_add,Polynomial.eval₂_add,Polynomial.coe_add,map_add] at *
    rw [hp,hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [atSite,Polynomial.eval₂_mul,PowerSeries.expand_C,x,c,redCoeffs]
theorem ratJump [CharP C l] (r : Row l j s i) (n : ℕ) (D : Polynomial C)
    (P : TestPoly C s.dim) (hD : D.coeff 0 ≠ 0) (h : Presents C r n D P)
    (y z : Fin s.dim → MvPolynomial (Fin s.dim) (RatFunc C))
    (low : ∀ b k, k < n → (vec s y b).coeff k = (vec s z b).coeff k) :
    let p := MvPolynomial.C ((algebraMap (Polynomial C) (RatFunc C) D)⁻¹) * II105.rationalize P
    MvPolynomial.aeval (R:=RatFunc C) y p - MvPolynomial.aeval (R:=RatFunc C) z p =
    ∑ e : r.A, if r.branch e = 1 ∨ r.branch e = l then
      MvPolynomial.C (atSite C l j (s.site i) (r.pol e)) ^ (l^n) *
      (if r.branch e = l then (vec s y (r.wire e)).coeff n ^ l - (vec s z (r.wire e)).coeff n ^ l
        else (vec s y (r.wire e)).coeff n - (vec s z (r.wire e)).coeff n) else 0 := by
  intro p
  let φ := MvPolynomial.map (σ:=Fin s.dim) (II155.rf C)
  let : CharP (MvPolynomial (Fin s.dim) (II155.E C)) l :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast ((φ.comp MvPolynomial.C).comp RatFunc.C),CharP.cast_eq_zero,map_zero])
  have he : φ.comp (algebraMap (RatFunc C) (MvPolynomial (Fin s.dim) (RatFunc C))) =
      MvPolynomial.C.comp (II155.rf C) := by
    ext x
    simp [φ]
  have hv (y : Fin s.dim → MvPolynomial (Fin s.dim) (RatFunc C)) (b : Fin s.count) (k : ℕ) :
      φ ((vec s y b).coeff k) = (vec s (fun a => φ (y a)) b).coeff k := by
    simp only [vec,WittVector.coeff_mk]
    split <;> simp
  have hl (b : Fin s.count) (k : ℕ) (hk : k < n) :
      (vec s (fun a => φ (y a)) b).coeff k = (vec s (fun a => φ (z a)) b).coeff k := by
    rw [← hv,← hv,low b k hk]
  apply MvPolynomial.map_injective _ (II155.rf C).injective
  change φ _ = φ _
  rw [map_sub,MvPolynomial.map_aeval,MvPolynomial.map_aeval,he]
  unfold p
  rw [bridge r n D P hD h,bridge r n D P hD h,jump _ _ _ _ _ hl,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have ep (x : RatFunc C) : φ (MvPolynomial.C x) = MvPolynomial.C (II155.rf C x) :=
    MvPolynomial.map_C _ _
  simp only [apply_ite φ,map_mul,map_pow,map_sub,map_zero,hv,ep,
    valSite _ (s.pos i).ne',RingHom.comp_apply,WittVector.map_coeff]
end II161
