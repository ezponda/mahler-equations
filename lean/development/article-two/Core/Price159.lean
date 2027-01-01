import Core.Bound159
import Core.Natural159
import Core.Reduce159
import Core.Variable159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II122
variable {R : Subring K}

open II157 II119

attribute [local instance] II118.psZero
variable {s : Columns l j G} {i : Fin s.count} {B : ℕ}

theorem ghostCost (r : Row l j s i) (h : r.fits B) :
    ∃ D : Polynomial (base l j), D.coeff 0 = 1 ∧
    D.natDegree ≤ room l B (s.site i) (s.len i) ∧
    ∀ k < s.len i, bounded (toPoly K s.dim) (room l B (s.site i) (s.len i))
      (MvPolynomial.map (PowerSeries.map (base l j).subtype)
        (MvPolynomial.C (D : PowerSeries (base l j)) * WittVector.ghostComponent k r.univ)) := by
  obtain ⟨⟨H,P,h0,bh,bp,eq⟩,pol⟩ := h
  obtain ⟨D,d0,bd,hD⟩ := denom (l:=l) H P r.seed eq h0 B bh bp _ (s.pos i) (s.len i)
  refine ⟨D,d0,bd.trans (by unfold room; rw [add_mul,one_mul]; omega),?_⟩
  intro k hk
  obtain ⟨W,bw,hw⟩ := hD k hk
  unfold Row.univ Row.run
  rw [map_add,map_sum,mul_add,mul_sum,map_add,map_sum]
  apply badd
  · rw [ghostU,← map_mul,hw,tr]
    exact bmono (polyB _ _) ((Polynomial.natDegree_map_le).trans
      (bw.trans (Nat.le_add_right _ _)))
  apply bsum
  intro e _
  rw [map_mul (WittVector.ghostComponent k),map_mul (WittVector.ghostComponent k),
    map_natCast,ghostU]
  obtain ⟨U,bu0,bu,hU⟩ := polyExp (r.pol e) (l^k*s.site i)
    (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (s.pos i).ne')
  rw [← expand_mul,hU,map_mul,map_mul,map_mul,map_natCast,tr,tr]
  apply bmono (bmul (polyB s.dim (D.map (base l j).subtype))
    (bmul (bmul (bnat (toPoly K s.dim) (scale l (r.branch e))) (polyB s.dim (U.map (base l j).subtype)))
      (varBound (base l j).subtype s (r.wire e) k (r.branch e))))
  have ub := bu.trans (Nat.mul_le_mul (pol e) (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hp.out.pos hk.le)))
  have ub' := Polynomial.natDegree_map_le (f:=(base l j).subtype) (p:=U)
  have bd' := Polynomial.natDegree_map_le (f:=(base l j).subtype) (p:=D)
  have pk : l^(k+1) ≤ l^(s.len i) := Nat.pow_le_pow_right hp.out.pos hk
  unfold room
  rw [add_mul,one_mul]
  omega

variable (C : Type) [Field C] [Algebra (ZMod l) C]
def redCoeffs (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
    (C : Type) [Field C] [Algebra (ZMod l) C] :=
  (algebraMap (ZMod l) C).comp (residue l j)
theorem evalRun (r : Row l j s i) (y : Fin s.dim → PowerSeries C) :
    WittVector.map (MvPolynomial.eval y)
      (WittVector.map (MvPolynomial.map (PowerSeries.map (redCoeffs l j C))) r.univ) =
      r.run (redLift l j C) y := by
  rw [Row.univ,natural,natural]
  congr 1
  · apply RingHom.ext
    intro x
    ext k
    simp only [RingHom.comp_apply,WittVector.map_coeff,universal,MvPolynomial.map_C,
      MvPolynomial.eval_C,redLift,redCoeffs]
  · funext k
    simp

def Presents (r : Row l j s i) (k : ℕ) (D : Polynomial C) (P : TestPoly C s.dim) :=
  toPoly C s.dim P = MvPolynomial.C (D : PowerSeries C) *
    (WittVector.map (MvPolynomial.map (PowerSeries.map (redCoeffs l j C))) r.univ).coeff k

theorem clear (r : Row l j s i) (h : r.fits B) (k : ℕ) (hk : k < s.len i) :
    ∃ (D : Polynomial C) (P : TestPoly C s.dim), D.coeff 0 = 1 ∧
      D.natDegree ≤ II156.cap l B (s.site i) (s.len i) ∧
      P.totalDegree ≤ II156.cap l B (s.site i) (s.len i) ∧ Presents C r k D P := by
  obtain ⟨D,d0,bd,hD⟩ := ghostCost r h
  let f := redCoeffs l j C
  obtain ⟨P,e,b⟩ := II159.reduce (base l j).subtype (fun _ _ h => Subtype.ext h)
    f r.univ D bd hD k hk
  refine ⟨(D.map f)^(l^s.len i),P,?_,?_,b.trans (room_le ..),e⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,d0,map_one,one_pow]
  rw [Polynomial.natDegree_pow,mul_comm]
  exact (Nat.mul_le_mul_right _ (Polynomial.natDegree_map_le.trans bd)).trans (room_le ..)

theorem evaluated (r : Row l j s i) (k : ℕ) (D : Polynomial C) (P : TestPoly C s.dim)
    (e : Presents C r k D P) (y : Fin s.dim → PowerSeries C) :
    germ y P = algebraMap (Polynomial C) (PowerSeries C) D *
      (r.run (redLift l j C) y).coeff k := by
  rw [← specialize,e,map_mul,MvPolynomial.eval_C,← evalRun,WittVector.map_coeff]
  rfl
