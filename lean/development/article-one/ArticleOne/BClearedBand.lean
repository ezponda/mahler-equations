import ArticleOne.BHeight
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D R C T : ℕ} {e : S → ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem band_denominator (a : I → Weight S M b D) (hs : Bases S)
    (norm : Normal S M e) (hm : 0 < M) (hb : 0 < b)
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    (p : 0 < T) (bd : ∀ i : S, cap R i + e i + b*(D+1) ≤ T)
    (v : J → Weight S (modulus S M R) b D)
    (li : Independent (fun j => (v j).seq))
    (src : ∀ j, ∃ i, ∃ r, generated S r ∧ (v j).seq = liftSeq r (a i).seq) :
    ∃ d : ℕ, 0 < d ∧ d ≤ height (Fintype.card J) (C*T^D) ∧
      ∀ m, generated S m → m ≤ R → ∀ i, ∀ A : J → K,
        HasPeriod (modulus S M R) (fun n => liftSeq m (a i).seq n - ∑ j, A j * (v j).seq n) →
        ∀ j, smallInt (height (Fintype.card J) (C*T^D)) ((d : K) * A j) := by
  have H (j : J) : sampled (fun i => cap R i + e i) (C*T^D) (v j) := by
    obtain ⟨i,r,pr,eq⟩ := src j
    exact sampled_lift (a i) hs (int i) (mass i) pr p bd _ eq
  obtain ⟨d,pos,le,E⟩ := common_denominator v hs (normal_dil hs norm (cap R))
    (Nat.mul_pos (dil_pos hs _) hm) hb li H
  refine ⟨d,pos,le,?_⟩
  intro m pm small i A h
  obtain ⟨w,hw⟩ := lift_weight (a i) hs pm small
  apply E w (sampled_lift (a i) hs (int i) (mass i) pm p bd w hw) A
  exact (congrArg (fun u : ℕ → K => HasPeriod (modulus S M R) (fun n => u n - ∑ j, A j * (v j).seq n)) hw).mpr h

theorem cap_log (hs : Bases S) (R : ℕ) (g : S) : cap R g ≤ Nat.log 2 R := by
  by_cases z : R = 0
  · simp [cap,z]
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_left (hs.gt g) _).trans (Nat.pow_log_le_self _ z)

theorem thresholds (hs : Bases S) (norm : Normal S M e) (hm : 0 < M) (R b D : ℕ) :
    ∀ i : S, cap R i + e i + b*(D+1) ≤ Nat.log 2 R + Nat.log 2 M + b*(D+1) := by
  intro i
  obtain ⟨N,eq,_⟩ := norm i
  apply Nat.add_le_add_right
  apply Nat.add_le_add (cap_log hs R i)
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_left (hs.gt i) _).trans
    (Nat.le_of_dvd hm (by rw [eq]; exact dvd_mul_right _ _))
end I6B
