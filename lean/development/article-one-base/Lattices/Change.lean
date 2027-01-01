import Lattices.Germs

/-! Exact change of every coefficient of a dilated T on removal of a prime,
including repeated factors in the dilation and arbitrary later deletions. -/
noncomputable section
namespace ShortB
open scoped Classical
variable {K : Type} [Field K] {p : ℕ} {I : Set ℕ}

lemma supp_drop (n : ℕ) :
    supported (I \ {p}) n ↔ supported I n ∧ (p.Prime → ¬ p ∣ n) := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun r hr hd => (h.2 r hr hd).1⟩,fun hp hd => (h.2 p hp hd).2 rfl⟩
  · rintro ⟨h,hh⟩
    refine ⟨h.1,fun r hr hd => ⟨h.2 r hr hd,?_⟩⟩
    intro hrp
    have e : r = p := hrp
    exact hh (e ▸ hr) (e ▸ hd)

lemma weights_drop (hp : p.Prime) (hi : p ∈ I) (n d : ℕ) :
    weights K I n d = weights K (I \ {p}) n d + weights K I (n*p) d := by
  by_cases hn : n ∣ d
  · unfold weights
    simp only [if_pos hn, ← Nat.dvd_div_iff_mul_dvd hn, ← Nat.div_div_eq_div_mul]
    by_cases h : p ∣ d/n
    · have hmul := map_mul (chi K I) p (d/n/p)
      rw [Nat.mul_div_cancel' h] at hmul
      have cp : chi K I p = 1 := if_pos ((supp_prime hp I).mpr hi)
      have cz : chi K (I \ {p}) (d/n) = 0 :=
        if_neg fun a => (supp_drop _ |>.mp a).2 hp h
      rw [if_pos h,cz,zero_add,hmul,cp,one_mul]
    · rw [if_neg h,add_zero]
      simp [chi,supp_drop,h]
  · have h : ¬ n*p ∣ d := fun h => hn (dvd_trans (dvd_mul_right _ _) h)
    simp [weights,hn,h]

theorem remove_prime (hp : p.Prime) (hi : p ∈ I) (n m : ℕ) :
    column K I n m = column K (I \ {p}) n m + column K I (n*p) m := by
  unfold column
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => weights_drop hp hi n d

lemma shift (hp : 0 < p) (I : Set ℕ) (n m : ℕ) :
    column K I (n*p) (p*m) = column K I n m := by
  unfold column
  let s := (p*m).divisors.filter fun d => p ∣ d
  have eq : ∑ d ∈ s, weights K I (n*p) d =
      ∑ d ∈ (p*m).divisors, weights K I (n*p) d := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hm
    exact if_neg fun h => hm (Finset.mem_filter.mpr
      ⟨hd,dvd_trans (dvd_mul_left _ _) h⟩)
  rw [← eq]
  symm
  apply Finset.sum_bij (fun d _ => p*d)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd),
       mul_ne_zero hp.ne' (Nat.ne_zero_of_mem_divisors hd)⟩,dvd_mul_right _ _⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro r hr
    obtain ⟨h1,d,he⟩ := Finset.mem_filter.mp hr
    refine ⟨d,Nat.mem_divisors.mpr ⟨?_,right_ne_zero_of_mul (Nat.ne_zero_of_mem_divisors h1)⟩,he.symm⟩
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [← he]
    exact Nat.dvd_of_mem_divisors h1
  · intro d _
    unfold weights
    simp only [Nat.mul_comm n p, Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_mul_left _ _ hp]

theorem no_shift (I : Set ℕ) (n m : ℕ) (h : ¬ p ∣ m) :
    column K I (n*p) m = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  exact if_neg fun g => h (dvd_trans (dvd_mul_left _ _)
    (dvd_trans g (Nat.dvd_of_mem_divisors hd)))

lemma local_column (I J : Set ℕ) (n m : ℕ)
    (bits : ∀ q : ℕ, q.Prime → q ≤ m → (q ∈ I ↔ q ∈ J)) :
    column K I n m = column K J n m := by
  apply Finset.sum_congr rfl
  intro d hd
  have e : supported I (d/n) ↔ supported J (d/n) := by
    refine and_congr_right fun h => forall_congr' fun q =>
      forall_congr' fun hq => forall_congr' fun dvd => ?_
    exact bits q hq ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) dvd).trans
      ((Nat.div_le_self _ _).trans (Nat.divisor_le hd)))
  simp [weights,chi,e]

theorem prefix_response (hp : p.Prime) (hi : p ∈ I) (J : Set ℕ) (n m : ℕ)
    (bits : ∀ q : ℕ, q.Prime → q ≤ m → (q ∈ J ↔ q ∈ I \ {p})) :
    column K I n m - column K J n m =
      if p ∣ m then column K I n (m/p) else 0 := by
  rw [local_column J (I \ {p}) n m bits,remove_prime hp hi,add_sub_cancel_left]
  split
  next h => exact (congrArg (column K I (n*p)) (Nat.mul_div_cancel' h).symm).trans (shift hp.pos I n (m/p))
  next h => exact no_shift I n m h
end ShortB
