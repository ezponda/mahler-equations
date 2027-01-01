import ArticleOne.I4ContactoOrders
import Exact.PeriodDegree
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
theorem closedK : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
def den (a : Label) : K[X] := (1-X^a.level)^(a.weight+1)
lemma denDegree (a : Label) : (den a).natDegree = a.level*(a.weight+1) := by
  rw [den,natDegree_pow,← natDegree_neg,neg_sub,← map_one (C : K →+* K[X]),
    natDegree_X_pow_sub_C,mul_comm]
lemma denZero (a : Label) : (den a).eval 0 = 1 := by
  simp [den,zero_pow a.positive.ne']
lemma denPole (a : Label) (τ x : Kˣ) (s : ℕ)
    (h : (shift (τ^s) (den a)).eval ((x : K)^s) = 0) : orderOf (τ*x) ∣ s*a.level := by
  change ((den a).comp _).eval _ = 0 at h
  rw [eval_comp,eval_mul,eval_C,eval_X,den,eval_pow,eval_sub,eval_one,eval_pow,eval_X] at h
  have t := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  rw [pow_mul,mul_pow,Units.val_pow_eq_pow_val,Units.val_mul,Units.val_pow_eq_pow_val x]
  exact t

lemma shiftSeries {p : ℕ} (g : Rot p) (P : K[X]) :
    ((shift g.val P : K[X]) : Series) = rotate g (P : Series) := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n ((P.comp (C _*X) : K[X]) : Series) =
    PowerSeries.coeff n (PowerSeries.rescale (rootVal p g) (P : Series))
  rw [coeff_coe,comp_C_mul_X_coeff,PowerSeries.coeff_rescale,coeff_coe]
  first | rfl | exact mul_comm _ _

theorem seedForm (a : Label) :
    ∃ P : K[X], P.natDegree ≤ (den a).natDegree ∧
      ∀ {p : ℕ} (g : Rot p) {s : ℕ}, 0 < s →
      (((shift (g.val^s) P).comp (X^s) : K[X]) : Series) =
        (((shift (g.val^s) (den a)).comp (X^s) : K[X]) : Series) *
          rotate g (V s (basisSeed (some a))) := by
  obtain ⟨P,b,e⟩ := ArticleI.denseDegree a le_rfl (s := 1) (t := a.level)
    Nat.one_pos (by simp)
  refine ⟨P,by rwa [denDegree],?_⟩
  intro p g s hs
  have t : (P : Series) = (den a : Series) * basisSeed (some a) := by
    simpa [Vone,periodFactor,den] using e
  rw [← expand_eq_comp_X_pow,← expand_eq_comp_X_pow,polyTranslate hs,polyTranslate hs,
    rotateDilate g hs]
  change V s ((shift (g^s).val P : K[X]) : Series) =
    V s ((shift (g^s).val (den a) : K[X]) : Series) * _
  have prod (u v : Series) : rotate (g^s) (u*v) = rotate (g^s) u * rotate (g^s) v :=
    map_mul (PowerSeries.rescale (rootVal p (g^s))) u v
  rw [shiftSeries,shiftSeries,t,prod,Vexpand hs.ne',Vexpand hs.ne',Vexpand hs.ne',map_mul]

def num (a : Label) := (seedForm a).choose
def dense (a : Label) (τ : Kˣ) (s : ℕ) :=
  pull s (shift (τ^s) (num a)) (shift (τ^s) (den a))

lemma denNZ (a : Label) (τ : Kˣ) : shift τ (den a) ≠ 0 := by
  refine (map_ne_zero_iff _ (shift_inj τ)).mpr ?_
  intro h
  have t := denZero a
  rw [h,eval_zero] at t
  exact zero_ne_one t

lemma denseBound (a : Label) (τ : Kˣ) {s : ℕ} (hs : 0 < s) :
    (dense a τ s).intDegree ≤ 0 := by
  unfold dense pull
  have d := compNZ hs (denNZ a (τ^s))
  by_cases n : (shift (τ^s) (num a)).comp (X^s) = 0
  · simp [n]
  rw [div_eq_mul_inv,RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero n)
    (inv_ne_zero (RatFunc.algebraMap_ne_zero d)),RatFunc.intDegree_inv,
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,natDegree_comp,
    natDegree_comp,shiftDeg,shiftDeg,← sub_eq_add_neg,sub_nonpos]
  exact_mod_cast Nat.mul_le_mul_right (X^s : K[X]).natDegree (seedForm a).choose_spec.1
