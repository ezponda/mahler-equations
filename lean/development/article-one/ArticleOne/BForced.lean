import ArticleOne.BRadius
noncomputable section
namespace I6B
open ArticleI Elim
open scoped Classical
variable {S : Alphabet} {M b D l C F U : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}

def orderCap (S : Alphabet) (H k d b D L : ℕ) :=
  (H+1)*2^((contactPoly S).eval (k+d+b*(D+1)+Nat.log 2 (2*L)))

def bill (S : Alphabet) (k d H B N Z b D L : ℕ) (C : ℝ) :=
  budget k d H (2^B) (4*bits (orderCap S H k d b D L+N+Z)) (S.card+D) C

theorem forced (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    {A : ℝ} (avg : ∀ i, avgFactor (a i) ≤ A)
    (hl : 0 < l) (t : List S) (p : ∀ i, Periodic (chain D l (a i).seq t))
    (ha : InDisc α) (Λ : Lattice α) (pf : 0 < F)
    {P : MvPolynomial I K} (hp : P ≠ 0) (bp : ∀ s, smallInt U (P.coeff s))
    (x : I → ℂ) (vx : Values (series a) α x) (rel : P.eval₂ embed x = 0)
    (Z : ℕ) (large : 1 ≤ (Z : ℝ)*(radiusCost α / 2)) (N : ℕ) :
    let R := factor D l t*N
    let L := modulus S M R
    let J := (inner S N).card
    ∃ k : ℕ, k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      (J : ℝ)*(radiusCost α / 2) ≤ bill S k (ySize Λ F P.totalDegree k)
        (testHeight Λ F N J M b D C R L k P U) (J/F+1) N Z b D L A := by
  intro R L J
  obtain ⟨k,v,Q,card,src,_,deg,h,bd,ord,zeros⟩ :=
    all_zeros a hs hm hb norm ind int mass hl t p ha Λ pf hp bp x vx rel N
  have E (j : Fin k) : ∃ i, ∃ r : ℕ, 0 < r ∧ (v j).seq = liftSeq r (a i).seq := by
    obtain ⟨i,r,hr,eq⟩ := src j
    refine ⟨i,r,?_,eq⟩
    obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp hr).2.1
    exact dil_pos hs w
  let H := testHeight Λ F N J M b D C R L k P U
  let cap := orderCap S H k (ySize Λ F P.totalDegree k) b D L
  have bound : 1 + (testSeries v Q).order ≤ ((cap+N+Z : ℕ) : ℕ∞) :=
    ord.trans (by exact_mod_cast (show cap ≤ cap+N+Z by omega))
  exact ⟨k,card,finite_budget a hs int avg v Q E deg h bd (by positivity) bound ha (by omega)
    (large.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left Z (cap+N)))
      (by linarith [cost_pos ha]))) zeros⟩
end I6B
