import CandidateI.Thin.ArithBoxV

/-!
# Sum of the houses of the coefficients of a polynomial over a number field

`l1 f = Σ_m house(f_m)`: subadditive, submultiplicative, `≥ house(f_m)`; `IntC f`: integral
coefficients, closed under sums and products. Used to bound the coefficients of the values
`Ψ(P) - R_0 V` in the first count of Lemma `shortmultiple`.
-/

set_option autoImplicit false
open Real Finset NumberField Module

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

variable {σ : Type*} {E : Type*} [Field E] [NumberField E]

/-- The sum of the houses of the coefficients. -/
def l1 (f : MvPolynomial σ E) : ℝ := ∑ m ∈ f.support, house (f.coeff m)

/-- Integral coefficients. -/
def IntC (f : MvPolynomial σ E) : Prop := ∀ m, IsIntegral ℤ (f.coeff m)

theorem house_zero' : house (0 : E) = 0 := by unfold house; simp

theorem l1_nonneg (f : MvPolynomial σ E) : 0 ≤ l1 f :=
  sum_nonneg fun _ _ => house_nonneg _

theorem house_coeff_le_l1 (f : MvPolynomial σ E) (m : σ →₀ ℕ) : house (f.coeff m) ≤ l1 f := by
  by_cases h : m ∈ f.support
  · exact single_le_sum (f := fun m => house (f.coeff m)) (fun _ _ => house_nonneg _) h
  · have : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    rw [this, house_zero']
    exact l1_nonneg f

theorem l1_eq_of_subset (f : MvPolynomial σ E) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    l1 f = ∑ m ∈ s, house (f.coeff m) := by
  refine sum_subset hs fun m _ hm => ?_
  have : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
  rw [this, house_zero']

theorem l1_add (f g : MvPolynomial σ E) : l1 (f + g) ≤ l1 f + l1 g := by
  rw [l1_eq_of_subset (f + g) MvPolynomial.support_add,
    l1_eq_of_subset f (subset_union_left (s₂ := g.support)),
    l1_eq_of_subset g (subset_union_right (s₁ := f.support)), ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [show (f + g).coeff m = f.coeff m + g.coeff m by simp]
  exact house_add_le _ _

theorem l1_neg (f : MvPolynomial σ E) : l1 (-f) = l1 f := by
  unfold l1
  rw [MvPolynomial.support_neg]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, house_neg']

theorem l1_sub (f g : MvPolynomial σ E) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]
  exact (l1_add f (-g)).trans_eq (by rw [l1_neg])

theorem l1_zero : l1 (0 : MvPolynomial σ E) = 0 := by simp [l1]

theorem l1_monomial_le (s : σ →₀ ℕ) (c : E) : l1 (MvPolynomial.monomial s c) ≤ house c := by
  rw [l1_eq_of_subset _ (MvPolynomial.support_monomial_subset (s := s) (a := c)), sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem l1_C_le (c : E) : l1 (MvPolynomial.C c : MvPolynomial σ E) ≤ house c := by
  rw [MvPolynomial.C_apply]
  exact l1_monomial_le 0 c

theorem l1_one_le : l1 (1 : MvPolynomial σ E) ≤ 1 := by
  rw [← MvPolynomial.C_1]
  exact (l1_C_le 1).trans_eq house_one'

theorem l1_X_le (i : σ) : l1 (MvPolynomial.X i : MvPolynomial σ E) ≤ 1 :=
  (l1_monomial_le _ _).trans_eq house_one'

theorem l1_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ E) :
    l1 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, l1 (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (l1_add _ _).trans (add_le_add le_rfl ih)

theorem l1_mul (f g : MvPolynomial σ E) : l1 (f * g) ≤ l1 f * l1 g := by
  have hf := MvPolynomial.as_sum f
  have hg := MvPolynomial.as_sum g
  calc l1 (f * g) = l1 ((∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a)) *
        ∑ b ∈ g.support, MvPolynomial.monomial b (g.coeff b)) := by rw [← hf, ← hg]
    _ = l1 (∑ a ∈ f.support, ∑ b ∈ g.support,
          MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)) := by
        rw [sum_mul_sum]
        simp only [MvPolynomial.monomial_mul_monomial]
    _ ≤ ∑ a ∈ f.support, ∑ b ∈ g.support, house (f.coeff a) * house (g.coeff b) := by
        refine (l1_sum _ _).trans (sum_le_sum fun a _ => ?_)
        refine (l1_sum _ _).trans (sum_le_sum fun b _ => ?_)
        exact (l1_monomial_le _ _).trans (house_mul_le _ _)
    _ = l1 f * l1 g := by rw [l1, l1, sum_mul_sum]

theorem l1_pow_le (f : MvPolynomial σ E) {A : ℝ} (hA : l1 f ≤ A) (hA1 : 1 ≤ A) (n : ℕ) :
    l1 (f ^ n) ≤ A ^ n := by
  induction n with
  | zero => simpa using (l1_one_le (σ := σ) (E := E))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (mul_le_mul ih hA (l1_nonneg _) (by positivity))

theorem l1_mprod_le {ι : Type*} (s : Multiset ι) (F : ι → MvPolynomial σ E) {A : ℝ}
    (hA : ∀ i, l1 (F i) ≤ A) (hA1 : 1 ≤ A) :
    l1 ((s.map F).prod) ≤ A ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simpa using (l1_one_le (σ := σ) (E := E))
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (A ^ _)]
    exact (l1_mul _ _).trans (mul_le_mul (hA i) ih (l1_nonneg _) (by linarith))

theorem l1_fprod_pow_le {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ E) (n : ι → ℕ)
    {A : ℝ} (hA : ∀ i, l1 (F i) ≤ A) (hA1 : 1 ≤ A) :
    l1 (∏ i ∈ s, F i ^ n i) ≤ A ^ (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (l1_one_le (σ := σ) (E := E))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, pow_add]
    exact (l1_mul _ _).trans (mul_le_mul (l1_pow_le _ (hA i) hA1 _) ih (l1_nonneg _)
      (by positivity))

omit [NumberField E] in
theorem IntC_add {f g : MvPolynomial σ E} (hf : IntC f) (hg : IntC g) : IntC (f + g) :=
  fun m => by rw [show (f + g).coeff m = f.coeff m + g.coeff m by simp]; exact (hf m).add (hg m)

omit [NumberField E] in
theorem IntC_sub {f g : MvPolynomial σ E} (hf : IntC f) (hg : IntC g) : IntC (f - g) :=
  fun m => by rw [MvPolynomial.coeff_sub]; exact (hf m).sub (hg m)

omit [NumberField E] in
theorem IntC_mul {f g : MvPolynomial σ E} (hf : IntC f) (hg : IntC g) : IntC (f * g) :=
  fun m => by
    rw [MvPolynomial.coeff_mul]
    exact IsIntegral.sum _ fun x _ => (hf x.1).mul (hg x.2)

omit [NumberField E] in
theorem IntC_C {c : E} (hc : IsIntegral ℤ c) : IntC (MvPolynomial.C c : MvPolynomial σ E) :=
  fun m => by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hc
    · exact isIntegral_zero

omit [NumberField E] in
theorem IntC_one : IntC (1 : MvPolynomial σ E) := by
  rw [← MvPolynomial.C_1]
  exact IntC_C isIntegral_one

omit [NumberField E] in
theorem IntC_X (i : σ) : IntC (MvPolynomial.X i : MvPolynomial σ E) :=
  fun m => by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero

omit [NumberField E] in
theorem IntC_sum {ι : Type*} (s : Finset ι) {F : ι → MvPolynomial σ E} (h : ∀ i ∈ s, IntC (F i)) :
    IntC (∑ i ∈ s, F i) :=
  fun m => by
    rw [MvPolynomial.coeff_sum]
    exact IsIntegral.sum _ fun i hi => h i hi m

omit [NumberField E] in
theorem IntC_pow {f : MvPolynomial σ E} (hf : IntC f) (n : ℕ) : IntC (f ^ n) := by
  induction n with
  | zero => simpa using (IntC_one (σ := σ) (E := E))
  | succ n ih => rw [pow_succ]; exact IntC_mul ih hf

omit [NumberField E] in
theorem IntC_mprod {ι : Type*} (s : Multiset ι) {F : ι → MvPolynomial σ E}
    (h : ∀ i, IntC (F i)) : IntC ((s.map F).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (IntC_one (σ := σ) (E := E))
  | cons i s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact IntC_mul (h i) ih

omit [NumberField E] in
theorem IntC_fprod {ι : Type*} (s : Finset ι) {F : ι → MvPolynomial σ E}
    (h : ∀ i, IntC (F i)) : IntC (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (IntC_one (σ := σ) (E := E))
  | @insert i s hi ih => rw [prod_insert hi]; exact IntC_mul (h i) ih

end

end CandidateI.Thin.Arith
