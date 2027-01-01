import ArticleOne.I4BaseCost
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical

def Legal (k p : ℕ) := Nat.Prime p ∧ 4 ≤ p ∧ ¬ p ∣ k
def weight (p : ℕ) : ℝ := 2 / ((p:ℝ)-2)
def root (k p : ℕ) : ZMod p := -((k : ZMod p)⁻¹)
def test (k p : ℕ) (x : ZMod p) : ℝ :=
  if x = 0 ∨ x = root k p then -1 else weight p

variable {k p : ℕ}

theorem weightBounds (h : Legal k p) : 0 < weight p ∧ weight p ≤ 1 := by
  have t : (4:ℝ) ≤ p := by exact_mod_cast h.2.1
  unfold weight
  exact ⟨div_pos (by norm_num) (by linarith), (div_le_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)⟩

theorem testBound (h : Legal k p) (x : ZMod p) : |test k p x| ≤ 1 := by
  unfold test
  split
  · norm_num
  · rw [abs_of_pos (weightBounds h).1]; exact (weightBounds h).2

theorem rootNe (h : Legal k p) : root k p ≠ 0 := by
  letI : Fact p.Prime := ⟨h.1⟩
  exact neg_ne_zero.mpr (inv_ne_zero (mt (ZMod.natCast_eq_zero_iff k p).mp h.2.2))

theorem testPrime (h : Legal k p) {q : ℕ} (a : q.Prime) (b : (k*q+1).Prime)
    (kp : 0 < k) (lt : p < q) : test k p q = weight p := by
  letI : Fact p.Prime := ⟨h.1⟩
  have n : (k:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k p).mp h.2.2
  have bound : q ≤ k*q+1 := (Nat.le_mul_of_pos_left q kp).trans (Nat.le_succ _)
  have no (m : ℕ) (pr : m.Prime) (l : p < m) : (m:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff m p).mp
      (h.1.coprime_iff_not_dvd.mp ((Nat.coprime_primes h.1 pr).mpr l.ne))
  unfold test
  apply if_neg
  rintro (e|e)
  · exact no q a lt e
  · apply no _ b (lt.trans_le bound)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,e,root,mul_neg,mul_inv_cancel₀ n,neg_add_cancel]

theorem twoExceptions [NeZero p] (r : ZMod p) (hr : r ≠ 0) (a b : ℝ) :
    (∑ x : ZMod p, if x = 0 ∨ x = r then a else b) = 2*a + ((p:ℝ)-2)*b := by
  have e (x : ZMod p) : (if x = 0 ∨ x = r then a else b) =
      b + (if x = 0 then a-b else 0) + (if x = r then a-b else 0) := by
    by_cases h : x = 0
    · subst x; simp [hr.symm]
    by_cases t : x = r <;> simp [h,t,hr] <;> ring
  simp_rw [e,sum_add_distrib]
  simp [ZMod.card]
  ring

theorem moments (h : Legal k p) [NeZero p] :
    (∑ x : ZMod p, test k p x) = 0 ∧
    (∑ x : ZMod p, test k p x * test k p x) = p * weight p := by
  have hp : (4:ℝ) ≤ p := by exact_mod_cast h.2.1
  have d : (p:ℝ)-2 ≠ 0 := by linarith
  constructor
  · unfold test
    rw [twoExceptions _ (rootNe h),weight,mul_div_cancel₀ _ d]
    norm_num
  · have eq (x : ZMod p) : test k p x * test k p x =
        if x = 0 ∨ x = root k p then 1 else weight p * weight p := by
      unfold test; split <;> simp
    simp_rw [eq]
    rw [twoExceptions _ (rootNe h),weight]
    field_simp
    ring

theorem crt {A : Alphabet} (ha : PrimeSet A) {x y : ℕ}
    (h : ∀ p ∈ A, x ≡ y [MOD p]) : x ≡ y [MOD ∏ p ∈ A, p] := by
  induction A using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p A hp ih =>
    have pr := ha p (mem_insert_self _ _)
    have rest : PrimeSet A := fun q h => ha q (mem_insert_of_mem h)
    have co : Nat.Coprime p (∏ q ∈ A, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pr (rest q h)).mpr (fun e => hp (e ▸ h))
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨h _ (mem_insert_self _ _),ih rest (fun q hq => h q (mem_insert_of_mem hq))⟩

def modulus (A : Alphabet) := ∏ p ∈ A, p

theorem crtSum (A : Alphabet) (ha : PrimeSet A) (F : ∀ p : ℕ, ZMod p → ℝ)
    [∀ p : A, NeZero p.val] :
    (∑ n ∈ range (modulus A), ∏ p ∈ A, F p n) = ∏ p : A, ∑ x : ZMod p.val, F p.val x := by
  let f : Fin (modulus A) → (∀ p : A, ZMod p.val) := fun i _ => i.val
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro i j e
      exact Fin.ext ((crt ha fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (congrFun e ⟨p,hp⟩)).eq_of_lt_of_lt i.isLt j.isLt)
    · rw [Fintype.card_pi,Fintype.card_fin]
      simp only [ZMod.card,modulus]
      exact prod_subtype A (fun _ => Iff.rfl) id
  rw [Fintype.prod_sum,← Fin.sum_univ_eq_sum_range (fun n => ∏ p ∈ A, F p n)]
  apply Fintype.sum_equiv (Equiv.ofBijective f bij)
  intro i
  exact prod_subtype A (fun _ => Iff.rfl) (fun p => F p i.val)
end I4Base.Moduli
