import ArticleOne.I4ContactoSimplex
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {φ : K →+* F} {s : Constants} {B : ℝ}

theorem weightPlace (φ : K →+* F) (pb : 2 ≤ B) (h : ∀ i ∈ s, ‖φ i‖ ≤ B)
    {n : ℕ} {a : K} (w : Weight s n a) : ‖φ a‖ ≤ B^n := by
  have b : 0 ≤ B := by linarith
  induction w with
  | zero => rw [map_zero,norm_zero]; positivity
  | one => simp
  | atom i hi => simpa using h i hi
  | neg _ ih => simpa using ih
  | mul _ _ i j =>
    rw [map_mul,norm_mul,pow_add]
    exact mul_le_mul i j (norm_nonneg _) (by positivity)
  | raise _ le ih => exact ih.trans (pow_le_pow_right₀ (by linarith) le)
  | @sum I t f n m le _ ih =>
    rw [map_sum,pow_add,mul_comm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum ih).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((by exact_mod_cast le : (t.card:ℝ) ≤ 2^m).trans
      (pow_le_pow_left₀ (by norm_num) pb _)) (by positivity)

theorem convergePlace (φ : K →+* F) {z : F} (lt : ‖z‖ < 1) {f : Series}
    (growth : LogGrowth f) :
    Summable (fun n => ‖placeTerm φ z f n‖) := by
  obtain ⟨s,k,h⟩ := growth
  obtain ⟨B,bd⟩ := (s.image fun i => ‖φ i‖).exists_le
  let A := max 2 B
  have pa : 2 ≤ A := le_max_left _ _
  have bound (i) (hi : i ∈ s) : ‖φ i‖ ≤ A :=
    (bd _ (mem_image_of_mem _ hi)).trans (le_max_right _ _)
  let d := ⌈A⌉₊*k
  have major := summable_pow_mul_geometric_of_norm_lt_one d
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using lt : ‖‖z‖‖ < 1)
  have summ := major.comp_injective (show Function.Injective (fun n : ℕ => n+1) from
    fun _ _ e => Nat.add_right_cancel e)
  by_cases zero : z = 0
  · subst z
    exact (hasSum_single 0 (f:=fun n => ‖placeTerm φ 0 f n‖)
      (fun j ne => by simp [placeTerm,zero_pow ne])).summable
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summ.div_const ‖z‖).mul_left (2^d))
  intro n
  obtain ⟨t,l,u⟩ := powerWindow (b:=2) (t:=n+1) (by decide) (by omega)
  have cost := weightPlace φ pa bound (h t n l)
  have ap : 0 ≤ A := by linarith
  have c : A ≤ (2:ℝ)^⌈A⌉₊ := (Nat.le_ceil A).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈A⌉₊)).le)
  have e : A^(k*t) ≤ 2^d*((n+1:ℕ):ℝ)^d := by
    refine (pow_le_pow_left₀ ap c _).trans ?_
    rw [← pow_mul,← mul_pow,show ⌈A⌉₊*(k*t) = t*d by unfold d;ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast u) _
  change ‖placeTerm φ z f n‖ ≤ 2^d*((((n+1:ℕ):ℝ)^d*‖z‖^(n+1))/‖z‖)
  rw [placeTerm,norm_mul,norm_pow,pow_succ ‖z‖,← mul_assoc,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr zero),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost.trans e) (by positivity)
