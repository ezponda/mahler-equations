import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Divisors

/-! The two germ assertions of B over an arbitrary field, and exact prime
removal for the dilated coefficient sequence. No finite specialisation. -/
noncomputable section
namespace ShortB
open scoped Classical
variable {ι : Type} {K : Type} [Field K]

def supported (I : Set ℕ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ I

lemma supp_mul (I : Set ℕ) (m n : ℕ) :
    supported I (m*n) ↔ supported I m ∧ supported I n := by
  constructor
  · rintro ⟨nz,h⟩
    exact ⟨⟨left_ne_zero_of_mul nz, fun p hp d => h p hp (dvd_mul_of_dvd_left d n)⟩,
      ⟨right_ne_zero_of_mul nz, fun p hp d => h p hp (dvd_mul_of_dvd_right d m)⟩⟩
  · rintro ⟨⟨hm,a⟩,⟨hn,b⟩⟩
    refine ⟨mul_ne_zero hm hn, fun p hp d => ?_⟩
    exact (hp.dvd_mul.mp d).elim (a p hp) (b p hp)

lemma supp_prime {p : ℕ} (hp : p.Prime) (I : Set ℕ) : supported I p ↔ p ∈ I :=
  ⟨fun h => h.2 p hp dvd_rfl, fun h => ⟨hp.ne_zero, fun _r hr d =>
    (Nat.prime_dvd_prime_iff_eq hr hp).mp d |>.symm ▸ h⟩⟩

def chi (K : Type) [Field K] (I : Set ℕ) : ℕ →* K where
  toFun n := if supported I n then 1 else 0
  map_one' := by simp [supported, Nat.not_prime_one]
  map_mul' m n := by simp only [supp_mul]; split_ifs <;> simp_all

def weights (K : Type) [Field K] (I : Set ℕ) (n d : ℕ) : K :=
  if n ∣ d then chi K I (d/n) else 0

/-- Coefficient at z^m of T_I(z^n), via h(z) = sum of all positive powers. -/
def column (K : Type) [Field K] (I : Set ℕ) (n m : ℕ) : K :=
  ∑ d ∈ m.divisors, weights K I n d

lemma column_one (I : Set ℕ) (m : ℕ) :
    column K I 1 m = ∑ d ∈ m.divisors, chi K I d := by
  simp [column, weights]

/-- Cancellation of the all-ones sequence in Dirichlet convolution. -/
lemma cancel_divisor (w : ℕ → K) (h0 : w 0 = 0)
    (h : ∀ m : ℕ, ∑ d ∈ m.divisors, w d = 0) : ∀ m, w m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · exact hz ▸ h0
    have H := h m
    rw [Finset.sum_eq_single_of_mem m (Nat.mem_divisors_self m hz)] at H
    · exact H
    · intro d hd hne
      exact ih d (lt_of_le_of_ne (Nat.divisor_le hd) hne)

/-- Sets may overlap arbitrarily. Distinctness is tested only on primes. -/
theorem distinct_labels [Fintype ι] (I : ι → Set ℕ)
    (sep : ∀ i j, i ≠ j → ∃ p : ℕ, p.Prime ∧ ¬(p ∈ I i ↔ p ∈ I j)) :
    LinearIndependent K (fun i => column K (I i) 1) := by
  have inj : Function.Injective (fun i => chi K (I i)) := by
    intro i j e
    by_contra ne
    obtain ⟨p,hp,diff⟩ := sep i j ne
    have u := DFunLike.congr_fun e p
    change (if supported (I i) p then (1:K) else 0) =
      (if supported (I j) p then (1:K) else 0) at u
    rw [supp_prime hp,supp_prime hp] at u
    split_ifs at u <;> simp_all
  have li := (linearIndependent_monoidHom ℕ K).comp (fun i => chi K (I i)) inj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp li c
  ext d
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  apply cancel_divisor (fun n => ∑ i, c i * chi K (I i) n) _ _ d
  · simp [chi,supported]
  · intro n
    have h := congrFun hc n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      column_one, Finset.mul_sum] at h
    rw [Finset.sum_comm]
    exact h

lemma column_at (I : Set ℕ) (n : ℕ) (hn : 0 < n) :
    column K I n n = 1 := by
  unfold column
  rw [Finset.sum_eq_single_of_mem n (Nat.mem_divisors_self n hn.ne')]
  · simp [weights, Nat.div_self hn, chi, supported, Nat.not_prime_one]
  · intro d hd ne
    exact if_neg fun h => ne (Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hd) h)

lemma column_before (I : Set ℕ) {n m : ℕ} (lt : m < n) :
    column K I n m = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  exact if_neg fun h => (not_le_of_gt lt) ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) h).trans
    (Nat.divisor_le hd))

theorem distinct_powers [Fintype ι] (I : Set ℕ) (n : ι → ℕ)
    (pos : ∀ i, 0 < n i) (inj : Function.Injective n) :
    LinearIndependent K (fun i => column K I (n i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s n
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have h := congrFun hc (n j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [column_at I _ (pos j),mul_one] at h
    exact (Finset.mem_filter.mp hj).2 h
  · intro l hl ne
    by_cases hz : c l = 0
    · rw [hz,zero_mul]
    have hle := hmin l (Finset.mem_filter.mpr ⟨hl,hz⟩)
    rw [column_before I (lt_of_le_of_ne hle fun e => ne (inj e.symm)),mul_zero]

end ShortB
