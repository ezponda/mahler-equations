import ArticleOne.I4ContactoAngleFejer
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def fejerProduct {ι : Type} [Fintype ι] (m : ℕ) (R : ι → ℕ) (t : ℝ) :=
  ∏ i, fejer m (t*R i)

def productFrequency {ι : Type} [Fintype ι] {m : ℕ}
    (R : ι → ℕ) (a : ι → Fin m) : ℤ :=
  ∑ i, (a i).val * (R i:ℤ)

theorem phaseExp_sum {ι : Type} (s : Finset ι) (x : ι → ℝ) :
    phaseExp (∑ i ∈ s, x i) = ∏ i ∈ s, phaseExp (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,phaseExp_add,ih]

theorem fejerProduct_expansion {ι : Type} [Fintype ι] {m : ℕ}
    (R : ι → ℕ) (t : ℝ) :
    (fejerProduct m R t:ℂ) =
      ((Fintype.card (ι → Fin m):ℂ)⁻¹)^2 *
        ∑ a : ι → Fin m, ∑ b : ι → Fin m,
          phaseExp ((productFrequency R a-productFrequency R b:ℤ)*t) := by
  simp only [fejerProduct,Complex.ofReal_prod,fejer_expansion,prod_mul_distrib]
  simp_rw [Fintype.prod_sum (κ:=fun _ : ι => Fin m)]
  rw [prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← inv_pow,pow_right_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [← phaseExp_sum]
  congr 1
  simp only [productFrequency,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sub_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem fejerProduct_nonneg {ι : Type} [Fintype ι] (m : ℕ) (R : ι → ℕ) (t : ℝ) :
    0 ≤ fejerProduct m R t :=
  prod_nonneg fun _ _ => fejer_nonneg _ _

theorem fejerProduct_le_factor {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (R : ι → ℕ) (t : ℝ) (i : ι) :
    fejerProduct m R t ≤ fejer m (t*R i) :=
  by
    unfold fejerProduct
    rw [← prod_erase_mul _ _ (mem_univ i)]
    have le : (∏ j ∈ (univ : Finset ι).erase i, fejer m (t*R j)) ≤ 1 :=
      prod_le_one₀ (fun _ _ => fejer_nonneg _ _) (fun _ _ => fejer_unit hm _)
    exact mul_le_of_le_one_left (fejer_nonneg _ _) le
