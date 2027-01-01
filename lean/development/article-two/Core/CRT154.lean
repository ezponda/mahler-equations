import Core.Labels153
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas
noncomputable section
namespace II154
open Polynomial
open scoped Classical
variable {K : Type} [Field K]

theorem taylorZero {F : K[X]} {w : K} {J : ℕ} (h : (X-C w)^(J+1) ∣ F)
    {s : ℕ} (hs : s ≤ J) : (taylor w F).coeff s = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (Nat.lt_succ_of_le hs)

theorem taylorMod {P : K[X]} (F : K[X]) {w : K} {J : ℕ} (h : (X-C w)^(J+1) ∣ P)
    {s : ℕ} (hs : s ≤ J) : (taylor w (F %ₘ P)).coeff s = (taylor w F).coeff s := by
  rw [modByMonic_eq_sub_mul_div,map_sub,coeff_sub,taylorZero (h.trans (dvd_mul_right _ _)) hs,sub_zero]

theorem taylorFin (P : K[X]) (hp : P.Monic) (ne : P ≠ 1) (F : K[X]) (w : K) (s : ℕ) :
    (∑ i : Fin P.natDegree, (taylor w (X^i.val)).coeff s * (F %ₘ P).coeff i.val) =
      (taylor w (F %ₘ P)).coeff s := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ (natDegree_modByMonic_lt F hp ne)]
  rw [map_sum,finsetSum_coeff,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [taylor_mul,taylor_C,coeff_C_mul,mul_comm]

theorem crt (P : K[X]) (hp : P.Monic) (V : Finset K) (J : ℕ)
    (h : ∀ v ∈ V, (X-C v)^(J+1) ∣ P) (v : K) (hv : v ∈ V) (r : ℕ) (hr : r ≤ J) :
    ∃ c : Fin P.natDegree → K, ∀ w ∈ V, ∀ s ≤ J,
      (∑ i : Fin P.natDegree, (taylor w (X^i.val)).coeff s * c i) =
      if w = v ∧ s = r then 1 else 0 := by
  let A := fun u : K => (X-C u)^(J+1)
  let B := ∏ u ∈ V.erase v, A u
  have cop : IsCoprime (A v) B := by
    apply IsCoprime.prod_right
    intro w hw
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne (Finset.mem_erase.mp hw).1.symm).isUnit).pow
  obtain ⟨U,T,e⟩ := cop
  let F := T*B*(X-C v)^r
  have ne : P ≠ 1 := by
    have d := natDegree_le_of_dvd (h v hv) hp.ne_zero
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at d
    have size : r < P.natDegree := lt_of_lt_of_le (Nat.lt_succ_of_le hr) d
    intro one
    rw [one,natDegree_one] at size
    omega
  refine ⟨fun i => (F %ₘ P).coeff i.val,?_⟩
  intro w hw s hs
  rw [taylorFin P hp ne F w s,taylorMod F (h w hw) hs]
  by_cases eq : w = v
  · subst w
    have d : A v ∣ F - (X-C v)^r := by
      refine ⟨-U*(X-C v)^r,?_⟩
      unfold F
      linear_combination (X-C v)^r * e
    have z := taylorZero d hs
    rw [map_sub,coeff_sub,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,coeff_X_pow] at z
    simpa using sub_eq_zero.mp z
  · have d : A w ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨eq,hw⟩)
    have z : A w ∣ F := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
    simpa [eq] using taylorZero z hs
end II154
