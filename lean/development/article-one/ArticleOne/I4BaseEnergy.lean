import ArticleOne.I4BasePeriod
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical
def family (k z : ℕ) := ((z.primesLE.filter (Legal k)).powerset).filter (fun A => modulus A ≤ z)
def gain (k z : ℕ) := ∑ A ∈ family k z, mass A
def signal (k z i : ℕ) := ∑ A ∈ family k z, wave k A i

variable {k z : ℕ} {A B : Alphabet}
theorem leg (h : A ∈ family k z) (p) (hp : p ∈ A) : Legal k p :=
  (mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hp)).2

theorem size (k z : ℕ) : (family k z).card ≤ z := by
  have inv (A) (h : A ∈ family k z) : (modulus A).primeFactors = A :=
    Nat.primeFactors_prod fun p t => (leg h p t).1
  have b : (family k z).card ≤ (Icc 1 z).card := by
    apply card_le_card_of_injOn modulus
    · intro A h
      exact mem_Icc.mpr ⟨prod_pos fun p t => (leg h p t).1.pos,(mem_filter.mp h).2⟩
    · intro A h B t e
      exact (inv A h).symm.trans ((congrArg Nat.primeFactors e).trans (inv B t))
  simpa using b

theorem cross (a : A ∈ family k z) (b : B ∈ family k z) (n : ℕ) :
    ∑ i ∈ range n, wave k A i * wave k B i ≤
      n * (if A = B then mass A else 0) + (z:ℝ)^2 := by
  have u : ∀ p ∈ A ∪ B, Legal k p := fun p t =>
    (mem_union.mp t).elim (leg a p) (leg b p)
  apply (waveSum u n).trans
  apply add_le_add_right
  have t : 0 < modulus (A ∩ B) := prod_pos fun p h => (leg a p (mem_inter.mp h).1).1.pos
  have e : modulus (A ∪ B) * modulus (A ∩ B) = modulus A * modulus B :=
    prod_union_inter (f := id)
  have l := (Nat.le_mul_of_pos_right _ t).trans
    (e.le.trans (Nat.mul_le_mul (mem_filter.mp a).2 (mem_filter.mp b).2))
  rw [sq]
  exact_mod_cast l

theorem energy (k z n : ℕ) :
    ∑ i ∈ range n, signal k z i ^ 2 ≤ n * gain k z + (z:ℝ)^4 := by
  let F := family k z
  unfold signal gain
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ A ∈ F, ∑ B ∈ F, (n * (if A = B then mass A else 0) + (z:ℝ)^2) := by
      apply sum_le_sum
      intro A a
      rw [sum_comm]
      exact sum_le_sum fun B b => cross a b n
    _ = n * (∑ A ∈ F, mass A) + (F.card:ℝ)^2*z^2 := by
      simp_rw [sum_add_distrib,← mul_sum]
      simp [F,sq,mul_assoc]
    _ ≤ _ := by
      have l : (F.card:ℝ) ≤ z := by exact_mod_cast size k z
      rw [show (z:ℝ)^4 = (z:ℝ)^2*z^2 by ring]
      gcongr

theorem capture {n q : ℕ} (h : q ∈ pairs k n) (kp : 0 < k) (t : z < q) :
    signal k z q = gain k z := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  apply sum_congr rfl
  intro A ha
  apply prod_congr rfl
  intro p hp
  have l := (Nat.mem_primesLE.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp ha).1 hp)).1).1
  exact testPrime (leg ha p hp) (Nat.prime_of_mem_primesLE a) b kp (l.trans_lt t)

theorem sieve (kp : 0 < k) (n z : ℕ) :
    (((pairs k n).card:ℝ)-z) * gain k z ^ 2 ≤ ((n:ℝ)+1)*gain k z + (z:ℝ)^4 := by
  let F := (pairs k n).filter (fun q => z < q)
  have sub : F ⊆ range (n+1) := fun q h => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  have small : pairs k n ⊆ F ∪ Icc 1 z := by
    intro q h
    by_cases t : z < q
    · exact mem_union_left _ (mem_filter.mpr ⟨h,t⟩)
    exact mem_union_right _ (mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp h).1).pos,le_of_not_gt t⟩)
  have c : (pairs k n).card ≤ F.card + z := by
    simpa using (card_le_card small).trans (card_union_le F (Icc 1 z))
  have l : ((pairs k n).card:ℝ)-z ≤ F.card := sub_le_iff_le_add.mpr (by exact_mod_cast c)
  apply (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  have e := energy k z (n+1)
  rw [Nat.cast_add,Nat.cast_one] at e
  apply le_trans _ e
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (signal k z i)))
  exact (sum_congr rfl fun q h => congrArg (· ^ 2)
    (capture (mem_filter.mp h).1 kp (mem_filter.mp h).2).symm).le
end I4Base.Moduli
