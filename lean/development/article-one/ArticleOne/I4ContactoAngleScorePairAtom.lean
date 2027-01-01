import ArticleOne.I4ContactoAngleScorePairReal
import ArticleOne.I4ContactoAngleScoreEquidist
import ArticleOne.I4ContactoAngleTests
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def atomPair {U : ℕ} (a t : Fin U → ℝ) (b c : Bool) : Set (PhaseSample U) :=
  {v | sampleCoordinate a v = b ∧ sampleCoordinate (fun j => a j+t j) v = c}

theorem measurableSet_atomPair {U : ℕ} (a t : Fin U → ℝ) (b c : Bool) :
    MeasurableSet (atomPair a t b c) :=
  (measurable_sampleCoordinate a (measurableSet_singleton b)).inter
    (measurable_sampleCoordinate (fun j => a j+t j) (measurableSet_singleton c))

theorem atomPair_integral {U : ℕ} (pU : 0 < U) (a t : Fin U → ℝ) (b c : Bool) :
    phaseAtom U (atomPair a t b c) =
      ENNReal.ofReal ((∑ k : Fin U, if b=c then 1/2-circleDistance (t k) else circleDistance (t k))/U) := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have term (k : Fin U) :
      uniformPhase ((Prod.mk k) ⁻¹' atomPair a t b c) =
        ENNReal.ofReal (if b=c then 1/2-circleDistance (t k) else circleDistance (t k)) := by
    have e : (Prod.mk k) ⁻¹' atomPair a t b c =
        (fun v => v+a k) ⁻¹' scoreJoint (t k) b c := by
      ext v
      simp only [Set.mem_preimage,atomPair,Set.mem_ofPred_eq,sampleCoordinate,scoreJoint,add_assoc]
    rw [e,uniformPhase_translate _ (measurableSet_scoreJoint _ _ _) (scoreJoint_period _ _ _),
      uniformPhase_joint_bound]
  rw [phaseAtom,Measure.prod_apply (measurableSet_atomPair _ _ _ _)]
  simp only [term,uniformMultiplier,lintegral_smul_measure,smul_eq_mul,lintegral_count,tsum_fintype]
  have z (k : Fin U) (_ : k ∈ (univ : Finset (Fin U))) :
      0 ≤ (if b=c then 1/2-circleDistance (t k) else circleDistance (t k)) := by
    split
    · exact sub_nonneg.mpr (circleDistance_le_half _)
    · exact abs_nonneg _
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr pU),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg z]
  simp only [div_eq_mul_inv,mul_comm ((U:ENNReal)⁻¹)]

theorem distanceMean_signed {M : ℕ} (pM : 2 ≤ M) {θ : ℝ}
    (adm : admissible (M^3) (1/(M:ℝ)^40) θ)
    {h : ℤ} (hn : h ≠ 0) (hh : h.natAbs ≤ M^2) :
    |distanceMean (M^44) ((h:ℝ)*θ)-1/4| ≤ 3/(M:ℝ) := by
  refine scoreDistanceMean pM (fun a ap ah => ?_)
  have ha : 0 < a*h.natAbs := Nat.mul_pos ap (Int.natAbs_pos.mpr hn)
  have hc : a*h.natAbs ≤ M^3 :=
    (Nat.mul_le_mul ah hh).trans_eq (pow_succ' M 2).symm
  have ht := circleDistance_lt.mpr (adm _ ha hc)
  have he : (h.natAbs:ℝ) = |(h:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [Nat.cast_mul,he] at ht
  rcases le_total 0 h with pos|neg
  · have z : 0 ≤ (h:ℝ) := by exact_mod_cast pos
    simpa only [abs_of_nonneg z,mul_assoc] using ht
  · have z : (h:ℝ) ≤ 0 := by exact_mod_cast neg
    simpa only [abs_of_nonpos z,mul_neg,neg_mul,circleDistance_neg,mul_assoc] using ht

theorem atomPair_bound {M : ℕ} (pM : 2 ≤ M) {θ : ℝ}
    (adm : admissible (M^3) (1/(M:ℝ)^40) θ)
    (j h : ℤ) (hn : h ≠ 0) (hh : h.natAbs ≤ M^2) (b c : Bool) :
    phaseAtom (M^44) (atomPair (fun k => j*(((k.val+1:ℕ):ℝ)*θ))
      (fun k => h*(((k.val+1:ℕ):ℝ)*θ)) b c) ≤ ENNReal.ofReal (1/4+3/(M:ℝ)) := by
  let n := M^44
  have pn : 0 < n := Nat.pow_pos (by omega)
  have o : (0:ℝ) < n := Nat.cast_pos.mpr pn
  rw [atomPair_integral pn]
  apply ENNReal.ofReal_le_ofReal
  have bd := distanceMean_signed pM adm hn hh
  rw [abs_le] at bd
  have sumEq : (∑ k : Fin n, circleDistance ((h:ℝ)*(((k.val+1:ℕ):ℝ)*θ)))/n =
      distanceMean n ((h:ℝ)*θ) := by
    unfold distanceMean
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => circleDistance (((k+1:ℕ):ℝ)*((h:ℝ)*θ))) n]
    apply sum_congr rfl
    intro k _
    congr 1
    ring
  change _ ≤ 1/4+3/(M:ℝ)
  by_cases e : b = c
  · simp only [ite_eq_left e,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
    change (n:ℝ)*(1/2)/n-(∑ k : Fin n, circleDistance ((h:ℝ)*(((k.val+1:ℕ):ℝ)*θ)))/n ≤ _
    rw [mul_comm (n:ℝ),mul_div_cancel_right₀ _ o.ne',sumEq]
    linarith only [bd.1]
  · simp only [ite_eq_right e]
    rw [sumEq]
    linarith only [bd.2]
