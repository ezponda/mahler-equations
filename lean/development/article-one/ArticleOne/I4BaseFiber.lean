import ArticleOne.I4BaseGeometric
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical
variable {A : Alphabet} {k L : ℕ}

theorem rebuild {n : ℕ} (h : n ≠ 0) (t : n.primeFactors ⊆ A) :
    ∏ p ∈ A, p ^ n.factorization p = n := by
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self h)
  unfold Finsupp.prod
  apply Eq.symm
  apply prod_subset (by rwa [Nat.support_factorization])
  intro p _ hp
  simp [Finsupp.notMem_support_iff.mp hp]

def supp (u : ℕ × ℕ) := (u.1*u.2).primeFactors
def code (A : Alphabet) (u : ℕ × ℕ) (p : ℕ) (_ : p ∈ A) :=
  (u.1.factorization p,u.2.factorization p)
def price (u : ℕ × ℕ) := (u.1:ℝ)⁻¹*(u.2:ℝ)⁻¹

theorem fiber (a : ∀ p ∈ A, Legal k p) (T : Finset (ℕ × ℕ))
    (h : ∀ u ∈ T, (0 < u.1 ∧ u.1 ≤ L) ∧ (0 < u.2 ∧ u.2 ≤ L) ∧ supp u = A) :
    ∑ u ∈ T, price u ≤ mass A := by
  have parts (u) (t : u ∈ T) : u.1.primeFactors ∪ u.2.primeFactors = A := by
    obtain ⟨b,c,d⟩ := h u t
    exact (Nat.primeFactors_mul b.1.ne' c.1.ne').symm.trans d
  let decode := fun (f : ∀ p, p ∈ A → ℕ × ℕ) =>
    ((∏ p ∈ A.attach, p.val ^ (f p p.property).1),(∏ p ∈ A.attach, p.val ^ (f p p.property).2))
  have inv (u) (t : u ∈ T) : decode (code A u) = u := by
    obtain ⟨b,c,_⟩ := h u t
    have d := parts u t
    unfold decode code
    rw [prod_attach A (fun p => p ^ u.1.factorization p),
      prod_attach A (fun p => p ^ u.2.factorization p),
      rebuild b.1.ne' (show u.1.primeFactors ⊆ A by rw [← d]; exact subset_union_left),
      rebuild c.1.ne' (show u.2.primeFactors ⊆ A by rw [← d]; exact subset_union_right)]
  have sub : T.image (code A) ⊆ A.pi (fun _ => box L) := by
    intro f hf
    obtain ⟨u,t,rfl⟩ := mem_image.mp hf
    obtain ⟨b,c,_⟩ := h u t
    apply mem_pi.mpr
    intro p hp
    have v : L ≤ p^L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (a p hp).1.two_le _)
    apply mem_erase.mpr
    constructor
    · have r : p ∈ u.1.factorization.support ∪ u.2.factorization.support := by
        rwa [Nat.support_factorization,Nat.support_factorization,parts u t]
      simp only [mem_union,Finsupp.mem_support_iff] at r
      simp [code]; tauto
    · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.factorization_le_of_le_pow (b.2.trans v))),mem_range.mpr (Nat.lt_succ_of_le
        (Nat.factorization_le_of_le_pow (c.2.trans v)))⟩
  have nn (p) (u) : 0 ≤ term p u := by unfold term; positivity
  apply le_trans _ (prod_le_prod₀ (s := A) (f := fun p => ∑ u ∈ box L, term p u) (fun p _ => sum_nonneg fun u _ => nn p u)
    (fun p t => localCost (a p t) L))
  rw [prod_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun f _ _ =>
    prod_nonneg fun (p : A) _ => nn p.val (f p p.property)))
  rw [sum_image (show Set.InjOn (code A) T from fun u hu v hv e =>
    (inv u hu).symm.trans ((congrArg decode e).trans (inv v hv)))]
  apply sum_le_sum
  intro u t
  conv_lhs => rw [← inv u t]
  simp [price,decode,term,prod_mul_distrib]
end I4Base.Moduli
