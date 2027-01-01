import Exact.Targets
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
open MvPolynomial Finset
open scoped Classical
namespace WindowCheck
variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Each slot and copy has a label even when the rows are equal. -/
noncomputable def target (ι : Type*) [Fintype ι] : ι →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun _ _ => 1)

theorem signed_permanent [Nontrivial R] (a : ι → ι → R) :
    (∏ j, (∑ i, C (a j i) * X i) : MvPolynomial ι R).coeff (target ι) =
    ∑ σ : Equiv.Perm ι, ∏ j, a j (σ j) := by
  rw [Fintype.prod_sum (κ := fun _ : ι => ι)
    (fun j i => C (a j i) * X i), coeff_sum]
  simp_rw [prod_mul_distrib, ← map_prod, coeff_C_mul]
  symm
  apply Fintype.sum_of_injective (fun σ : Equiv.Perm ι => (σ : ι → ι))
  · intro σ τ h
    exact Equiv.ext (congrFun h)
  · intro f h
    have ns : ¬ Function.Surjective f :=
      fun sf => h ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sf),rfl⟩
    have z : (∏ j, X (f j) : MvPolynomial ι R).coeff (target ι) = 0 := by
      by_contra hn
      apply ns
      intro i
      have tv : i ∈ (∏ j, X (f j) : MvPolynomial ι R).vars := by
        apply (mem_vars_iff_mem_support i).mpr
        refine ⟨target ι, mem_support_iff.mpr hn, Finsupp.mem_support_iff.mpr ?_⟩
        simp [target]
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (vars_prod (fun j => X (f j) : ι → MvPolynomial ι R) tv)
      rw [vars_X,mem_singleton] at hj
      exact ⟨j,hj.symm⟩
    rw [z,mul_zero]
  · intro σ
    have e : (∏ j, X (σ j) : MvPolynomial ι R) = monomial (target ι) 1 := by
      rw [Equiv.prod_comp σ (fun j => X j : ι → MvPolynomial ι R)]
      simpa [target] using (prod_X_pow (R:=R) (fun _ : ι => 1) univ)
    rw [e,coeff_monomial,if_pos rfl,mul_one]

/-- Drop entire groups of signed terms. No individual contribution
in a discarded group is required to vanish. -/
theorem regroup {A B : Type*} [DecidableEq B] (s : Finset A) (tag : A → B)
    (kept : Finset B) (w : A → R)
    (cancel : ∀ b ∈ s.image tag, b ∉ kept →
      ∑ a ∈ s with tag a = b, w a = 0) :
    ∑ a ∈ s, w a = ∑ a ∈ s with tag a ∈ kept, w a := by
  have bound : ∀ a ∈ s, tag a ∈ s.image tag ∪ kept :=
    fun a ha => mem_union.mpr (Or.inl (mem_image_of_mem tag ha))
  rw [← sum_fiberwise_eq_sum_filter s kept tag w, ← sum_fiberwise_of_maps_to bound w]
  symm
  apply sum_subset subset_union_right
  intro b hb h
  exact cancel b ((mem_union.mp hb).resolve_right h) h
/-- Exactly one factor of J(0) is restored, even if several
positions have identical sizes or identical constant terms. -/
theorem signed_ratios {K : Type*} [Field K] (active : Finset ι)
    (w c : ι → K) (unit : ∀ i, c i ≠ 0) (off : ∀ i ∉ active, w i = c i) :
    (∏ i, w i) = (∏ i, c i) * ∏ i ∈ active, w i / c i := by
  have ex : (∏ i ∈ active, w i / c i) = ∏ i, w i / c i := by
    refine prod_subset (subset_univ active) ?_
    intro i _ h
    rw [off i h, div_self (unit i)]
  rw [ex, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (mul_div_cancel₀ (w i) (unit i)).symm

end WindowCheck



/-! Each exterior record fixes operator indices, exterior seed indices and
subtotals. The local choices retain labels. A signed cancellation is used
only on complete fibres above a polynomial degree bound. -/
noncomputable section
namespace WindowCheck
open scoped Classical
variable {K : Type} [Field K]
variable {O P : Type} [Fintype O] [Fintype P]
variable (B : O → P → Type) [∀ o p, Fintype (B o p)]

theorem fibreCap (u : O → K) (v : ∀ o p, B o p → K)
    (m : O → P → ℕ) (cap : P → ℕ) (C : O → P → Polynomial K)
    (degree : ∀ o p, (C o p).natDegree ≤ cap p)
    (eq : ∀ o p, ∑ b, v o p b = (C o p).coeff (m o p)) :
    (∑ o, ∑ a : ∀ p, B o p, u o * ∏ p, v o p (a p)) =
      ∑ o, ∑ a : ∀ p, B o p, if ∀ p, m o p ≤ cap p then u o * ∏ p, v o p (a p) else 0 := by
  apply sum_congr rfl
  intro o _
  by_cases h : ∀ p, m o p ≤ cap p
  · simp only [if_pos h]
  simp only [if_neg h,sum_const_zero,← mul_sum,← Fintype.prod_sum]
  push Not at h
  obtain ⟨p,hp⟩ := h
  rw [prod_eq_zero (mem_univ p) (by rw [eq,Polynomial.coeff_eq_zero_of_natDegree_lt
    ((degree o p).trans_lt hp)]),mul_zero]

theorem residual {A : Type} [Fintype A] (H e : A → ℕ) (w r : ℕ) (h : ℤ)
    (high : ∀ a, w < H a) (le : h ≤ w) (split : h = r + (∑ a, H a*e a : ℕ)) :
    0 ≤ h ∧ (∀ a, e a = 0) ∧ h = r := by
  have off (a : A) : e a = 0 := by
    by_contra v
    have d := (Nat.le_mul_of_pos_right (H a) (Nat.pos_of_ne_zero v)).trans
      (single_le_sum (f:=fun a => H a*e a) (fun _ _ => Nat.zero_le _) (mem_univ a))
    have := high a
    omega
  simp [off] at split
  simp [off,split]

variable {S M E : Type} [Fintype S] [Fintype M] [Fintype E]
abbrev ArrayData (S M E : Type) := (S → M) × (S → E)
def assigned (ok : S → S → M → E → Prop) (σ : Equiv.Perm S) (a : ArrayData S M E) :=
  ∀ j, ok j (σ j) (a.1 (σ j)) (a.2 j)

omit [Fintype S] [Fintype M] [Fintype E] in
theorem assignmentUnique (ok : S → S → M → E → Prop)
    (sep : ∀ j k i m e d, ok j i m e → ok k i m d → j = k)
    {σ τ : Equiv.Perm S} {a : ArrayData S M E}
    (l : assigned ok σ a) (r : assigned ok τ a) : σ = τ := by
  apply Equiv.ext
  intro j
  have g := r (τ.symm (σ j))
  rw [Equiv.apply_symm_apply] at g
  have eq := sep _ _ _ _ _ _ (l j) g
  exact (τ.apply_symm_apply (σ j)).symm.trans (congrArg τ eq.symm)

def readSlots (σ : Equiv.Perm S) : ArrayData S M E ≃ (S → M × E) where
  toFun a j := (a.1 (σ j), a.2 j)
  invFun v := (fun i => (v (σ.symm i)).1, fun j => (v j).2)
  left_inv a := by ext <;> simp
  right_inv v := by ext <;> simp

def slotEntry (ok : S → S → M → E → Prop) (u : S → M → K) (v : S → E → K)
    (c : S → K) (j i : S) :=
  ∑ t : M × E, if ok j i t.1 t.2 then u i t.1*(v j t.2/c j) else 0

def rawWeight (u : S → M → K) (v : S → E → K) (a : ArrayData S M E) :=
  (∏ i, u i (a.1 i))*(∏ j, v j (a.2 j))

theorem fixedCount (ok : S → S → M → E → Prop) (u : S → M → K) (v : S → E → K)
    (c : S → K) (nz : ∀ j, c j ≠ 0) (σ : Equiv.Perm S) :
    (∑ a : ArrayData S M E, if assigned ok σ a then rawWeight u v a else 0) =
      (∏ j, c j) * ∏ j, slotEntry ok u v c j (σ j) := by
  unfold slotEntry
  rw [Fintype.prod_sum,mul_sum]
  apply Fintype.sum_equiv (readSlots σ)
  intro a
  change _ = _ * ∏ j, if ok j (σ j) (a.1 (σ j)) (a.2 j) then
    u (σ j) (a.1 (σ j))*(v j (a.2 j)/c j) else 0
  by_cases good : assigned ok σ a
  · rw [if_pos good,← prod_mul_distrib,rawWeight,← Equiv.prod_comp σ (fun i => u i (a.1 i)),
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [if_pos (good j)]
    field_simp [nz j]
  rw [if_neg good]
  unfold assigned at good
  push Not at good
  obtain ⟨j,h⟩ := good
  symm
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ j) (if_neg h)

theorem signedCount (ok : S → S → M → E → Prop) (u : S → M → K) (v : S → E → K)
    (c : S → K) (nz : ∀ j, c j ≠ 0)
    (sep : ∀ j k i m e d, ok j i m e → ok k i m d → j = k)
    (keep : ArrayData S M E → Prop)
    (isolated : ∀ a, rawWeight u v a ≠ 0 → keep a → ∃ σ, assigned ok σ a)
    (restore : ∀ σ a, rawWeight u v a ≠ 0 → assigned ok σ a → keep a) :
    (∑ a, if keep a then rawWeight u v a else 0) =
      (∏ j, c j) * (∏ i, ∑ j, C (slotEntry ok u v c i j) * X j : MvPolynomial S K).coeff (target S) := by
  rw [signed_permanent,mul_sum]
  simp_rw [← fixedCount ok u v c nz]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases z : rawWeight u v a = 0
  · simp [z]
  by_cases h : keep a
  · obtain ⟨σ,e⟩ := isolated a z h
    rw [if_pos h,sum_eq_single_of_mem σ (mem_univ _),if_pos e]
    intro τ _ ne
    exact if_neg (fun m => ne (assignmentUnique ok sep m e))
  rw [if_neg h]
  symm
  exact sum_eq_zero fun σ _ => if_neg (fun m => h (restore σ a z m))
end WindowCheck
