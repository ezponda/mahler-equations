import Exact.Uniform
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Localization.Integral

/-! A fixed finite extension, one common integer denominator and a house
bound simultaneously for all expressions of logarithmic cost at most n. -/
noncomputable section
namespace ArticleI
open scoped Classical nonZeroDivisors
open Finset
variable {L : IntermediateField ℚ K} {s : Constants} {D : ℕ} {B : ℝ}

def controlled (D : ℕ) (B : ℝ) (n : ℕ) (y : L) :=
  IsIntegral ℤ ((D : L)^n*y) ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ y‖ ≤ B^n

theorem controlLarger {n m : ℕ} {y : L} (hb : 2 ≤ B) (h : controlled D B n y)
    (le : n ≤ m) : controlled D B m y := by
  refine ⟨?_,fun σ => (h.2 σ).trans (pow_le_pow_right₀ (by linarith : 1 ≤ B) le)⟩
  rw [← Nat.sub_add_cancel le,pow_add,mul_assoc]
  exact ((isIntegral_natCast (R:=ℤ) D).pow _).mul h.1

theorem controlSum {ι : Type} {n m : ℕ} {t : Finset ι} {f : ι → L}
    (hb : 2 ≤ B) (size : t.card ≤ 2^m) (h : ∀ i ∈ t, controlled D B n (f i)) :
    controlled D B (n+m) (∑ i ∈ t, f i) := by
  constructor
  · rw [mul_sum]
    exact IsIntegral.sum _ fun i hi => (controlLarger hb (h i hi) (Nat.le_add_right n m)).1
  intro σ
  have pos : 0 ≤ B := by linarith
  rw [map_sum,pow_add,mul_comm]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun i hi => (h i hi).2 σ))
  rw [sum_const,nsmul_eq_mul]
  have e : (t.card : ℝ) ≤ 2^m := by exact_mod_cast size
  exact mul_le_mul_of_nonneg_right (e.trans (pow_le_pow_left₀ (by norm_num) hb m))
    (pow_nonneg pos n)

theorem weightLift (hb : 2 ≤ B)
    (atoms : ∀ x ∈ s, ∃ y : L, y.val = x ∧ controlled D B 1 y)
    {n : ℕ} {x : K} (h : Weight s n x) :
    ∃ y : L, y.val = x ∧ controlled D B n y := by
  have pos : 0 ≤ B := by linarith
  induction h with
  | zero => exact ⟨0,rfl,by simp [controlled,pow_nonneg pos,isIntegral_zero]⟩
  | one => exact ⟨1,rfl,by simp [controlled,isIntegral_one]⟩
  | atom x h => exact atoms x h
  | neg _ ih =>
    obtain ⟨y,rfl,u,v⟩ := ih
    exact ⟨-y,rfl,by rw [mul_neg];exact u.neg,fun σ => by simpa using v σ⟩
  | mul _ _ i j =>
    obtain ⟨y,rfl,u,v⟩ := i
    obtain ⟨z,rfl,w,a⟩ := j
    refine ⟨y*z,rfl,?_,fun σ => ?_⟩
    · rw [pow_add,mul_mul_mul_comm]
      exact u.mul w
    · rw [map_mul,norm_mul,pow_add]
      exact mul_le_mul (v σ) (a σ) (norm_nonneg _) (by positivity)
  | sum t f size _ ih =>
    choose! y e b using ih
    refine ⟨∑ i ∈ t, y i,?_,controlSum hb size b⟩
    change L.val (∑ i ∈ t, y i) = _
    rw [map_sum]
    exact sum_congr rfl e
  | raise _ le ih =>
    obtain ⟨y,rfl,a⟩ := ih
    exact ⟨y,rfl,controlLarger hb a le⟩

theorem integerScale [FiniteDimensional ℚ L] (y : L) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L)*y) := by
  obtain ⟨m,h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) y (IsIntegral.of_finite ℚ y)
  have nz : m.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  refine ⟨m.val.natAbs,Int.natAbs_pos.mpr nz,?_⟩
  change IsIntegral ℤ (m.val • y) at h
  rw [zsmul_eq_mul] at h
  rcases le_total 0 m.val with a|a
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg a];exact h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos a,Int.cast_neg,neg_mul]
    exact h.neg

theorem commonField (s : Constants) :
    ∃ (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L)
      (D : ℕ) (B : ℝ), 0 < D ∧ 2 ≤ B ∧ ∀ n x, Weight s n x →
      ∃ y : L, y.val = x ∧ controlled D B n y := by
  let L := IntermediateField.adjoin ℚ (s : Set K)
  have fin : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    fun x _ => (isIntegral_algebraMap_iff (R:=ℚ)).mp
      (mem_algebraicClosure_iff.mp x.property).isIntegral
  let y (i : s) : L := ⟨i.val,IntermediateField.subset_adjoin ℚ (s : Set K) i.property⟩
  choose d hd hi using fun i => integerScale (y i)
  let D := ∏ i, d i
  obtain ⟨B,hb⟩ := (univ.image (fun a : s × (L →ₐ[ℚ] ℂ) => ‖a.2 (y a.1)‖)).exists_le
  have b : 2 ≤ max 2 B := le_max_left _ _
  refine ⟨L,fin,D,max 2 B,prod_pos (fun i _ => hd i),b,fun n x h => weightLift b ?_ h⟩
  intro x hx
  let i : s := ⟨x,hx⟩
  refine ⟨y i,rfl,?_,fun σ => ?_⟩
  · obtain ⟨m,e⟩ := dvd_prod_of_mem d (mem_univ i)
    rw [pow_one,show D = d i*m from e,Nat.cast_mul,mul_comm (d i : L),mul_assoc]
    exact (isIntegral_natCast m).mul (hi i)
  · rw [pow_one]
    exact le_trans (hb _ (mem_image_of_mem _ (mem_univ (i,σ)))) (le_max_right _ _)
end ArticleI
