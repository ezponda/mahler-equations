import Lattices.Germs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Directional derivatives over the prescribed coefficient field.
The vectors are grouped by exponent before testing a derivative. -/
noncomputable section
namespace ShortB
open scoped Classical
open MvPolynomial Filter Topology
variable {ι E : Type} [Fintype ι] [Field E]

def dir (v : ι → E) (P : MvPolynomial ι E) : MvPolynomial ι E :=
  ∑ i, v i • pderiv i P

lemma dir_mul_X (v : ι → E) (P : MvPolynomial ι E) (j : ι) :
    dir v (P * X j) = dir v P * X j + v j • P := by
  classical
  unfold dir
  simp only [pderiv_mul,smul_add,Finset.sum_add_distrib,Finset.sum_mul,smul_mul_assoc]
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro l _ ne
    rw [pderiv_X_of_ne ne.symm,mul_zero,smul_zero]

lemma dir_degree (v : ι → E) {P : MvPolynomial ι E} (hp : 0 < P.totalDegree) :
    (dir v P).totalDegree < P.totalDegree := by
  apply (Finset.sup_lt_iff hp).mpr
  intro m hm
  have nz := mem_support_iff.mp hm
  rw [dir,coeff_sum] at nz
  obtain ⟨i,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  rw [coeff_smul,smul_eq_mul,coeff_pderiv] at h
  have mem := mem_support_iff.mpr (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have b := le_totalDegree mem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at b
  exact b

lemma some_partial [CharZero E] {P : MvPolynomial ι E} (hp : 0 < P.totalDegree) :
    ∃ i, pderiv i P ≠ 0 := by
  by_contra! h
  have e : P = C (P.coeff 0) := by
    ext m
    by_cases hz : 0 = m
    · simp [← hz]
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp (Ne.symm hz)
    have c := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h, MvPolynomial.coeff_zero, Finsupp.zero_apply, Finsupp.sub_add_single_one_cancel hi] at c
    let u : ι →₀ ℕ := m - Finsupp.single i 1
    have hc : (u i : E) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (u i)
    rw [coeff_C,if_neg hz]
    exact (mul_eq_zero.mp c.symm).resolve_right hc
  exact hp.ne' (totalDegree_eq_zero_iff_eq_C.mpr e)

def row (g : ι → ℕ → E) (J : Set ι) (d : ℕ) (i : ι) : E :=
  if i ∈ J then g i d else 0

lemma active_row {g : ι → ℕ → E} (hg : LinearIndependent E g)
    {P : MvPolynomial ι E} {j : ι} (hp : pderiv j P ≠ 0)
    {J : Set ι} (hj : j ∈ J) : ∃ d, dir (row g J d) P ≠ 0 := by
  by_contra! allzero
  apply hp
  ext m
  let c : ι → E := fun i => if i ∈ J then (pderiv i P).coeff m else 0
  have h : ∑ i, c i • g i = 0 := by
    ext d
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have e := congrArg (fun Q : MvPolynomial ι E => Q.coeff m) (allzero d)
    rw [dir, coeff_sum, MvPolynomial.coeff_zero, Finsupp.zero_apply] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : i ∈ J <;> simp [c,row,b,coeff_smul,mul_comm]
  simpa [c,hj] using Fintype.linearIndependent_iff.mp hg c h j

variable [Algebra E ℂ]

def line (x : ι → ℂ) (v : ι → E) (t : ℂ) (i : ι) : ℂ :=
  x i + t * algebraMap E ℂ (v i)

theorem line_derivative (x : ι → ℂ) (v : ι → E) (t : ℂ) (P : MvPolynomial ι E) :
    HasDerivAt (fun z => aeval (line x v z) P) (aeval (line x v t) (dir v P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dir]; exact hasDerivAt_const _ _
  | add p q hp hq =>
    have e : dir v (p+q) = dir v p + dir v q := by
      simp only [dir,map_add,smul_add,Finset.sum_add_distrib]
    simp only [e,map_add]
    exact hp.add hq
  | mul_X p i ih =>
    have l : HasDerivAt (fun z => line x v z i) (algebraMap E ℂ (v i)) t := by
      simpa only [line,one_mul] using
        (((hasDerivAt_id' t).mul_const (algebraMap E ℂ (v i))).const_add (x i))
    simp only [dir_mul_X,map_add,map_mul,aeval_X,Algebra.smul_def,AlgHom.commutes]
    rw [mul_comm (algebraMap E ℂ (v i))]
    exact ih.mul l

theorem invariant {v : ι → E} {P : MvPolynomial ι E} (h : dir v P = 0)
    (x : ι → ℂ) (t : ℂ) : aeval (line x v t) P = aeval x P := by
  have d := fun z => line_derivative x v z P
  have e := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
    (fun z => by rw [(d z).deriv,h,map_zero]) t 0
  have h0 : line x v 0 = x := by ext i; simp [line]
  rw [h0] at e
  exact e

end ShortB
