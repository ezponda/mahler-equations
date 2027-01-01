import ArticleOne.BClearedBand
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {J : Type} [Fintype J] {L H U d : ℕ}

theorem numerator (u : ℕ → K) (z : u 0 = 0) (pos : 0 < L) (p : HasPeriod L u)
    (h : ∀ n, 0 < n → n ≤ L → smallInt H ((d : K)*u n)) :
    ∃ B : Polynomial K, Represents (PowerSeries.mk u) B (1-Polynomial.X^L) ∧
      B.natDegree ≤ L ∧ ∀ n, smallInt H ((d : K)*B.coeff n) := by
  refine ⟨_,periodic_rep pos p,?_,?_⟩
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ L)
  intro n
  rw [PowerSeries.coeff_trunc,mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn,z,smallInt]
  by_cases le : n ≤ L
  · have eq : (if L ≤ n then u (n-L) else 0) = 0 := by
      split
      · rw [Nat.sub_eq_zero_of_le le,z]
      rfl
    rw [eq,sub_zero,ite_eq_left (by omega)]
    exact h n (by omega) le
  simp [show ¬ n < L+1 by omega,smallInt]

theorem cleared_difference (u : K) (v A : J → K) (hu : smallInt U u)
    (hv : ∀ j, smallInt U (v j)) (hd : d ≤ H)
    (ha : ∀ j, smallInt H ((d : K)*A j)) :
    smallInt ((Fintype.card J + 1)*(H*U)) ((d : K)*(u - ∑ j, A j*v j)) := by
  obtain ⟨x,hx,bx⟩ := hu
  choose y hy by' using hv
  choose a he be using ha
  refine ⟨(d : ℤ)*x - ∑ j, a j*y j,?_,?_⟩
  · simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum,hx,he,hy,
      mul_sub,Finset.mul_sum,mul_assoc]
  rw [add_mul,one_mul,add_comm]
  apply (Int.natAbs_sub_le _ _).trans
  apply Nat.add_le_add
  · simpa [Int.natAbs_mul] using Nat.mul_le_mul hd bx
  apply (Int.natAbs_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun j => (a j*y j).natAbs)
    (g := fun _ => H*U) (fun j _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (be j) (by' j))

variable {S : Alphabet} {M b D C : ℕ}

theorem first_period_bound (a : Weight S M b D) (hs : Bases S) (int : Integral a)
    (mass : a.massBound ≤ C) {j n : ℕ} (pj : generated S j) (hn : 0 < n) (le : n ≤ L) :
    smallInt (C*(Nat.log 2 L + 1)^D) (liftSeq j a.seq n) := by
  have sm (i : S) : ν n i ≤ Nat.log 2 L + 1 := by
    apply Nat.le_succ_of_le
    apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.pow_le_pow_left (hs.gt i) _).trans
    exact (Nat.le_of_dvd hn pow_padicValNat_dvd).trans le
  obtain ⟨z,hz,bz⟩ := lift_small a hs int mass pj (Nat.succ_pos _) hn sm
  exact ⟨z,by simpa using hz,by simpa using bz⟩

theorem band_numerator {I : Type} (a : I → Weight S M b D) (hs : Bases S)
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    (v : J → Weight S L b D)
    (src : ∀ j, ∃ i, ∃ r, generated S r ∧ (v j).seq = liftSeq r (a i).seq)
    (i : I) {m : ℕ} (pm : generated S m) (A : J → K) (hd : d ≤ H)
    (ha : ∀ j, smallInt H ((d : K)*A j)) (pos : 0 < L)
    (p : HasPeriod L (fun n => liftSeq m (a i).seq n - ∑ j, A j * (v j).seq n)) :
    ∃ B : Polynomial K, Represents (PowerSeries.mk
      (fun n => liftSeq m (a i).seq n - ∑ j, A j * (v j).seq n)) B (1-Polynomial.X^L) ∧
      B.natDegree ≤ L ∧ ∀ n, smallInt ((Fintype.card J + 1)*(H*(C*(Nat.log 2 L + 1)^D)))
        ((d : K)*B.coeff n) := by
  apply numerator _ (by simp [liftSeq,Weight.seq]) pos p
  intro n hn le
  apply cleared_difference _ _ _ (first_period_bound _ hs (int i) (mass i) pm hn le) _ hd ha
  intro j
  obtain ⟨k,r,pr,eq⟩ := src j
  rw [eq]
  exact first_period_bound _ hs (int k) (mass k) pr hn le
end I6B
