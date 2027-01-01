import ArticleOne.I4ContactoAngleNegMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

lemma stripCost {l t : ℝ} (pl : 0 ≤ l) (pt : 0 ≤ t) :
    0 ≤ stripArea l t ∧ stripArea l t ≤ l^2 := by
  unfold stripArea
  split_ifs with h h'
  · exact ⟨by nlinarith [mul_nonneg pt (sub_nonneg.mpr h)],by nlinarith [sq_nonneg (l-t)]⟩
  · exact ⟨sq_nonneg _,pow_le_pow_left₀ (by linarith) (by linarith) 2⟩
  exact ⟨le_rfl,sq_nonneg _⟩

lemma kernelStrip {l t : ℝ} (pl : 0 < l) :
    stripArea l t-(min t l)^2 = 2*l^2*kernel (t/l) := by
  unfold stripArea kernel
  simp only [div_le_iff₀ pl,one_mul]
  by_cases h : t ≤ l
  · simp only [h,ite_true,min_eq_left h]
    field_simp
    <;> ring
  simp only [h,ite_false,min_eq_right (le_of_not_ge h)]
  split_ifs <;> field_simp <;> ring

lemma squareSummable {ι : Type} (l : ι → ℝ) {g R : ℝ} (pg : 0 < g) (pR : 0 < R)
    (pl : ∀ i, 0 < l i) (cap : ∀ i, l i ≤ R)
    (sum : Summable fun i => l i^(2-g)) : Summable fun i => l i^2 := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (sum.mul_left (R^g))
  intro i
  calc
    _ = l i^(2-g)*l i^g := by rw [← rpow_add (pl i),show 2-g+g=2 by ring,rpow_two]
    _ ≤ _ := by
      rw [mul_comm (R^g)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (pl i).le (cap i) pg.le)
        (rpow_nonneg (pl i).le _)

theorem momentIneq {ι κ : Type} [Countable ι] [Countable κ] {g R : ℝ}
    (P : ι → Triangle) (N : κ → Triangle)
    (pg : 0 < g) (pR : 0 < R)
    (pl : ∀ i, 0 < (P i).leg) (nl : ∀ i, 0 < (N i).leg)
    (pCap : ∀ i, (P i).leg ≤ R) (nCap : ∀ i, (N i).leg ≤ R)
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g))
    (strip : ∀ t ≥ 0, (∑' i, ENNReal.ofReal (stripArea (P i).leg t)) ≤
      (∑' i, ENNReal.ofReal ((min t (P i).leg)^2)) +
      (∑' j, ENNReal.ofReal (min (2*(N j).leg*t) ((N j).leg^2)))) :
    ∀ t > 0, (∑' i, 2*posMoment g (P i).leg t) ≤ ∑' j, negMoment g (N j).leg t := by
  intro t pt
  let L := fun i => stripArea (P i).leg t
  let U := fun i => (min t (P i).leg)^2
  let V := fun j => min (2*(N j).leg*t) ((N j).leg^2)
  have ss := squareSummable (fun i => (P i).leg) pg pR pl pCap sp
  have ts := squareSummable (fun j => (N j).leg) pg pR nl nCap sn
  have lpos (i) : 0 ≤ L i := (stripCost (pl i).le pt.le).1
  have upos (i) : 0 ≤ U i := sq_nonneg _
  have vpos (j) : 0 ≤ V j := le_min (by have h := nl j;positivity) (sq_nonneg _)
  have sL := Summable.of_nonneg_of_le lpos (fun i => (stripCost (pl i).le pt.le).2) ss
  have sU := Summable.of_nonneg_of_le upos (fun i =>
    pow_le_pow_left₀ (le_min pt.le (pl i).le) (min_le_right _ _) 2) ss
  have sV := Summable.of_nonneg_of_le vpos (fun j => min_le_right _ _) ts
  have h := strip t pt.le
  change (∑' i, ENNReal.ofReal (L i)) ≤
    (∑' i, ENNReal.ofReal (U i)) + (∑' j, ENNReal.ofReal (V j)) at h
  rw [← ENNReal.ofReal_tsum_of_nonneg lpos sL,← ENNReal.ofReal_tsum_of_nonneg upos sU,
      ← ENNReal.ofReal_tsum_of_nonneg vpos sV,
      ← ENNReal.ofReal_add (tsum_nonneg upos) (tsum_nonneg vpos)] at h
  have ineq := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (tsum_nonneg upos) (tsum_nonneg vpos))).mp h
  have one (i) : 2*posMoment g (P i).leg t = t^(-1-g)*(L i-U i) := by
    unfold L U posMoment
    rw [kernelStrip (pl i)]
    ring
  simp_rw [one,negMoment,mul_comm (min _ _)]
  rw [(sL.sub sU).tsum_mul_left,sL.tsum_sub sU]
  change _ ≤ ∑' j, t^(-1-g)*V j
  rw [sV.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (by linarith) (rpow_nonneg pt.le _)
