import CandidateI.InfinitePrimes.Selection

/-! A reserve with prescribed common gaps, divergent reciprocal sum and relative upper density one. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open Filter Finset
open scoped Classical

/-- The number of elements of `P` up to `N` divided by the number of primes up to `N` (`Nat.primesLE N` is the set of these primes). -/
def density (P : Set ℕ) (N : ℕ) : ℝ :=
  ((cut N P).card : ℝ) / N.primesLE.card

/-- `P` is a set of primes of upper relative density one among the primes, and `∑_{p ∈ P} 1/p = ∞`. -/
def Large (P : Set ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p) ∧ limsup (density P) atTop = 1 ∧
  ¬ Summable (fun p : P => (1 : ℝ) / p.val)

private def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (1 : ℝ) / p

private theorem mass_le (s : Finset ℕ) : mass s ≤ s.card := by
  calc
    _ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      refine sum_le_sum fun p _ => ?_
      rcases Nat.eq_zero_or_pos p with rfl | h
      · norm_num
      exact div_le_self (by norm_num) (by exact_mod_cast h)
    _ = _ := by simp

private theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

private theorem big (j y : ℕ) :
    ∃ N : ℕ, y < N ∧ (j + 2 : ℝ) * (y + 1) < mass N.primesLE := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (j + 2 : ℝ) * (y + 1))
    (fun p => Set.indicator_nonneg (by intros; positivity) p) fun n => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter]
  refine (mass_mono ?_).trans (h (n + y + 1) (by omega))
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hp; omega,hq⟩

set_option maxHeartbeats 600000 in
private theorem size {P : Set ℕ} (prime : ∀ p ∈ P, Nat.Prime p)
    (blocks : ∀ j : ℕ, ∃ N y : ℕ, j ≤ N ∧
      (j + 2 : ℝ) * (y + 1) < mass N.primesLE ∧
      ∀ p ∈ N.primesLE, y < p → p ∈ P) : Large P := by
  have estimates (j : ℕ) : ∃ N y : ℕ, j ≤ N ∧
      (j + 2 : ℝ) * (y + 1) < N.primesLE.card ∧
      (N.primesLE.card : ℝ) ≤ y + 1 + ((cut N P).card : ℝ) ∧ (j : ℝ) < mass (cut N P) := by
    obtain ⟨N,y,hN,hm,hb⟩ := blocks j
    have sub : N.primesLE ⊆ Iic y ∪ cut N P := by
      intro p hp
      rcases le_or_gt p y with le | lt
      · exact mem_union_left _ (mem_Iic.mpr le)
      exact mem_union_right _ (mem_cut.mpr ⟨(Nat.mem_primesLE.mp hp).1,hb p hp lt⟩)
    refine ⟨N,y,hN,hm.trans_le (mass_le _),?_,?_⟩
    · have h := (card_le_card sub).trans (card_union_le _ _)
      rw [Nat.card_Iic] at h
      exact_mod_cast h
    · have h : mass (Iic y ∪ cut N P) ≤ mass (Iic y) + mass (cut N P) := by
        unfold mass
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
      have a := mass_le (Iic y)
      rw [Nat.card_Iic,Nat.cast_add,Nat.cast_one] at a
      nlinarith [mass_mono sub, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) y]
  refine ⟨prime, le_antisymm ?_ ?_, ?_⟩
  · apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0)
      (fun i => by unfold density; positivity))
    refine Eventually.of_forall fun N => ?_
    have sub : cut N P ⊆ N.primesLE := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(mem_cut.mp hp).1,prime p (mem_cut.mp hp).2⟩
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card sub) (by positivity)
  · refine le_limsup_of_le (show IsBoundedUnder (· ≤ ·) atTop (density P) from ?_) ?_
    · refine ⟨1, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
      have sub : cut N P ⊆ N.primesLE := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_cut.mp hp).1,prime p (mem_cut.mp hp).2⟩
      exact div_le_one_of_le₀ (by exact_mod_cast card_le_card sub) (by positivity)
    intro b hb
    by_contra! lt
    obtain ⟨m,hm⟩ := eventually_atTop.1 hb
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1 - b))
    obtain ⟨N,y,hN,hc,hd,-⟩ := estimates (m+k)
    have pos : 0 < (N.primesLE.card : ℝ) := lt_trans (by positivity) hc
    have q := (div_le_iff₀ pos).mp (hm N (by omega))
    have step : 1 < ((m+k : ℕ) + 2 : ℝ) * (1-b) := by
      push_cast
      nlinarith [(div_lt_iff₀ (by linarith : 0 < 1-b)).mp hk, Nat.cast_nonneg (α := ℝ) m]
    have bad := mul_lt_mul_of_pos_left hc (sub_pos.mpr lt)
    have more := mul_lt_mul_of_pos_right step (show (0:ℝ) < y+1 by positivity)
    linarith
  · intro hs
    have sm : Summable (P.indicator (fun p : ℕ => (1:ℝ) / p)) := summable_subtype_iff_indicator.mp hs
    obtain ⟨j,hj⟩ := exists_nat_gt (∑' n, P.indicator (fun p : ℕ => (1:ℝ) / p) n)
    obtain ⟨N,_,_,_,_,h⟩ := estimates j
    have le := sm.sum_le_tsum (Iic N) (fun n _ => Set.indicator_nonneg (by intros; positivity) n)
    simp only [Set.indicator, ← sum_filter] at le
    exact (h.trans_le le).not_ge hj.le

theorem reserve (H : ℕ → ℕ) (grow : ∀ x, x < H x) :
    ∃ P : Set ℕ, Large P ∧ ∀ (n : ℕ) (S : Fin n → Set ℕ),
      (∀ i, (S i \ P).Finite) → ∃ᶠ x in atTop, Gap S x (H x) := by
  choose next hn using big
  let X : ℕ → ℕ := Nat.rec 2 fun j x => next j (H x)
  have step (j : ℕ) : H (X j) < X (j+1) := (hn j _).1
  have mono : StrictMono X := strictMono_nat_of_lt_succ fun j => (grow _).trans (step j)
  let P := {p : ℕ | p.Prime ∧ ∃ j, H (X j) < p ∧ p ≤ X (j+1)}
  refine ⟨P, size (fun _ hp => hp.1) ?_, ?_⟩
  · intro j
    exact ⟨X (j+1), H (X j), (Nat.le_succ j).trans (mono.id_le _), (hn j _).2,
      fun p hp h => ⟨(Nat.mem_primesLE.mp hp).2,j,h,(Nat.mem_primesLE.mp hp).1⟩⟩
  intro n S h
  have small : ∀ᶠ x in atTop, ∀ i p, p ∈ S i \ P → p ≤ x := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨m,hm⟩ := (h i).bddAbove
    filter_upwards [eventually_ge_atTop m] with x hx p hp
    exact (hm hp).trans hx
  refine frequently_atTop.2 fun m => ?_
  obtain ⟨j,hj,hs⟩ := ((eventually_ge_atTop m).and small).exists
  refine ⟨X j,hj.trans (mono.id_le _),fun i p hp lt => ?_⟩
  have mem : p ∈ P := by
    by_contra no
    exact lt.not_ge ((hs i p ⟨hp,no⟩).trans (mono.id_le _))
  obtain ⟨_,k,lo,hi⟩ := mem
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · exact (lt.not_ge (hi.trans (mono.monotone hkj))).elim
  · exact lo
  · exact (step j).trans_le ((mono.monotone hjk).trans ((grow _).trans lo).le)

end CandidateI.InfinitePrimes
