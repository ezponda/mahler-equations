import Exact.Targets
noncomputable section
namespace ArticleI

variable {S : Alphabet}

theorem indexPos (hs : PrimeSet S) (a : S →₀ ℕ) : 0 < index S a :=
  Finset.prod_pos fun p _ => pow_pos (hs p p.property).pos _

theorem indexFactor (hs : PrimeSet S) (a : S →₀ ℕ) (p : S) :
    (index S a).factorization p = a p := by
  unfold index
  rw [Nat.factorization_prod_apply (g := fun q : S => q.val ^ a q) (fun q _ => pow_ne_zero _ (hs q q.property).ne_zero),
    Finset.sum_eq_single p]
  · simp [Nat.factorization_pow,(hs p p.property).factorization]
  · intro q _ ne
    have hv : q.val ≠ p.val := fun e => ne (Subtype.ext e)
    simp [Nat.factorization_pow,(hs q q.property).factorization,Finsupp.single_eq_of_ne hv.symm]
  · simp

theorem indexInj (hs : PrimeSet S) : Function.Injective (index S) := by
  intro a b eq
  ext p
  rw [← indexFactor hs a p,eq,indexFactor hs b p]

def component (f : Series) (n : ℕ) := embed (PowerSeries.coeff n f)

theorem atMinimum (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0) :
    ∃ a ∈ P.support, 0 < index S a ∧
      (∀ j ∈ P.support.erase a, index S a < index S j) ∧
      ∀ (f : Series) (n : ℕ),
      embed (P.coeff a) * component f n =
        component (applyOp S P f) (index S a * n) -
          ∑ j ∈ P.support.erase a, embed (P.coeff j) *
            component (V (index S j) f) (index S a * n) := by
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image _ (index S) (MvPolynomial.support_nonempty.mpr hp)
  refine ⟨a,ha,indexPos hs _,?_,?_⟩
  · intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hm _ hj) (fun eq => hne (indexInj hs eq.symm))
  · intro f n
    unfold component applyOp
    rw [← Finset.sum_erase_add _ _ ha,map_add,map_sum,map_add,map_sum]
    simp only [PowerSeries.coeff_smul,smul_eq_mul,map_mul,V,PowerSeries.coeff_mk,
      dvd_mul_right,if_true,add_sub_cancel_left,Nat.mul_div_cancel_left _ (indexPos hs a)]


theorem earlierIndex {m j n k : ℕ} (hj : m < j) (hn : (m+1)*k ≤ n) :
    (m*n)/j + k ≤ n := by
  let i := m*n/j
  have t : (m+1)*i ≤ m*n := le_trans
    (Nat.mul_le_mul_right _ (show m+1 ≤ j from hj)) (Nat.mul_div_le _ _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
  rw [Nat.mul_add,Nat.add_mul m 1 n,Nat.one_mul]
  exact Nat.add_le_add t hn

theorem uniqueness {P : MvPolynomial S K} (hs : PrimeSet S) (hp : P ≠ 0)
    {f g : Series} (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g)
    (h : applyOp S P f = applyOp S P g) : f = g := by
  obtain ⟨a,ha,hm,hl,eq⟩ := atMinimum hs hp
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simpa only [hz,PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    apply embed.injective
    apply mul_left_cancel₀ ((_root_.map_ne_zero embed).mpr (MvPolynomial.mem_support_iff.mp ha))
    change embed (P.coeff a) * component f n = embed (P.coeff a) * component g n
    rw [eq,eq g,h]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have lt : index S a * n / index S j < n :=
      (Nat.div_lt_iff_lt_mul (lt_trans hm (hl j hj))).mpr (by
        rw [Nat.mul_comm n]
        exact Nat.mul_lt_mul_of_pos_right (hl j hj) (by omega))
    simp only [component,V,PowerSeries.coeff_mk,ih _ lt]
end ArticleI
