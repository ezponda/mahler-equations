import Core.Arch109
noncomputable section
namespace II109
open Finset PowerSeries II105
open scoped Classical
variable {E : Type} [Field E] [NumberField E]
theorem submul (τ : E →+* ℂ) (F G : PowerSeries E) (T : ℕ) :
    TruncNorm τ (F*G) T ≤ TruncNorm τ F T * TruncNorm τ G T := by
  let s := range (T+1)
  let t := s.sigma (fun i => antidiagonal i)
  let f := fun u : ℕ × ℕ => ‖τ (coeff u.1 F)‖ * ‖τ (coeff u.2 G)‖
  let g := fun u : Σ _ : ℕ, ℕ × ℕ => u.2
  have inj : Set.InjOn g t := by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj e
    change p = q at e
    subst q
    have a : p.1+p.2 = i := mem_antidiagonal.mp (mem_sigma.mp hi).2
    have b : p.1+p.2 = j := mem_antidiagonal.mp (mem_sigma.mp hj).2
    rw [← a,← b]
  have sub : t.image g ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨⟨i,u⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_sigma.mp h
    have z : u.1+u.2 = i := mem_antidiagonal.mp b
    have l : i < T+1 := mem_range.mp a
    exact mem_product.mpr ⟨mem_range.mpr (show u.1 < T+1 by omega),mem_range.mpr (show u.2 < T+1 by omega)⟩
  calc
    _ ≤ ∑ u ∈ t, f (g u) := by
      unfold t
      rw [sum_sigma]
      apply sum_le_sum
      intro i _
      rw [coeff_mul,map_sum]
      refine (norm_sum_le _ _).trans_eq ?_
      apply sum_congr rfl
      intro p _
      rw [map_mul,norm_mul]
    _ = ∑ p ∈ t.image g, f p := (sum_image inj).symm
    _ ≤ ∑ p ∈ s ×ˢ s, f p := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [sum_product,TruncNorm,TruncNorm,sum_mul_sum]

def Tr (T D : ℕ) (B : ℝ) (F : PowerSeries E) :=
  (∀ τ : E →+* ℂ, TruncNorm τ F T ≤ B) ∧ ∀ i ≤ T, IsIntegral ℤ ((D:E)*coeff i F)
variable {T D d : ℕ} {A B : ℝ} {F G : PowerSeries E}
theorem Tr.mul (h : Tr T D A F) (k : Tr T d B G) : Tr T (D*d) (A*B) (F*G) := by
  constructor
  · intro τ
    exact (submul τ F G T).trans (mul_le_mul (h.1 τ) (k.1 τ)
      (sum_nonneg fun _ _ => norm_nonneg _) ((show 0 ≤ TruncNorm τ F T from
        sum_nonneg fun _ _ => norm_nonneg _).trans (h.1 τ)))
  · intro i hi
    rw [coeff_mul,Nat.cast_mul,Finset.mul_sum]
    apply IsIntegral.sum
    intro p hp
    have e := mem_antidiagonal.mp hp
    rw [mul_mul_mul_comm]
    exact (h.2 _ (by omega)).mul (k.2 _ (by omega))

theorem Tr.shift (m : ℕ) : Tr T 1 1 ((X : PowerSeries E)^m) := by
  constructor
  · intro τ
    simp only [TruncNorm,coeff_X_pow,apply_ite τ,map_one,map_zero,apply_ite (fun x : ℂ => ‖x‖),norm_one,norm_zero]
    rw [sum_ite_eq']
    split <;> norm_num
  · intro i _
    rw [coeff_X_pow,Nat.cast_one,one_mul]
    split
    · exact isIntegral_one
    · exact isIntegral_zero

theorem Tr.prod {I : Type} (s : Finset I) (f : I → PowerSeries E) (h : ∀ i ∈ s, Tr T D B (f i)) :
    Tr T (D^s.card) (B^s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Tr.shift (E:=E) (T:=T) 0)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',pow_succ',prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem shortSum {I : Type} (s : Finset I) (z : I → ℤ) (m : I → ℕ)
    (f : I → Fin d → PowerSeries E) (hz : ∀ i ∈ s, |(z i:ℝ)| ≤ A)
    (h : ∀ i ∈ s, ∀ j, Tr T D B (f i j)) (n : ℕ) (hn : n ≤ T) :
    let F := ∑ i ∈ s, C (z i : E) * (X ^ m i * ∏ j, f i j)
    IsIntegral ℤ ((D:E)^d * coeff n F) ∧
      ∀ τ : E →+* ℂ, ‖τ (coeff n F)‖ ≤ s.card * (A * B^d) := by
  have b (i : I) (hi : i ∈ s) : Tr T (D^d) (B^d) (X ^ m i * ∏ j, f i j) := by
    simpa using (Tr.shift (m i)).mul (Tr.prod univ (f i) (fun j _ => h i hi j))
  dsimp only
  rw [map_sum,Finset.mul_sum]
  constructor
  · apply IsIntegral.sum
    intro i hi
    rw [coeff_C_mul,mul_left_comm]
    have t := (b i hi).2 n hn
    rw [Nat.cast_pow] at t
    exact (isIntegral_intCast (R:=ℤ) (z i)).mul t
  · intro τ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    suffices ∀ i ∈ s, ‖τ (coeff n (C (z i : E) * (X ^ m i * ∏ j, f i j)))‖ ≤ A*B^d by
      exact (sum_le_sum this).trans_eq (by simp)
    intro i hi
    rw [coeff_C_mul,map_mul,norm_mul,map_intCast,Complex.norm_intCast]
    have t := (b i hi).1 τ
    have u := hz i hi
    exact mul_le_mul u ((single_le_sum (f:=fun r => ‖τ (coeff r (X ^ m i * ∏ j, f i j))‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans t)
      (norm_nonneg _) ((abs_nonneg _).trans u)
