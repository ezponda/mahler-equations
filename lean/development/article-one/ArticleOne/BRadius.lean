import ArticleOne.BTwoMeans
noncomputable section
namespace I6B
open ArticleI Real Metric
open scoped Classical
variable {S : Alphabet} {k d H B w M b D N Y : ℕ} {α : K}

theorem radius_fit (_ha : InDisc α) (py : 0 < Y) (ny : N ≤ Y)
    (wy : w ≤ Y) (large : 1 ≤ (Y : ℝ)*(radiusCost α / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ 1 ≤ δ^2*(2:ℝ)^(4*bits Y) ∧ w*δ ≤ 1 ∧
      ∀ m : ℕ, m ≤ N → m*δ ≤ radiusCost α / 2 := by
  have p : (1:ℝ) ≤ Y := by exact_mod_cast py
  refine ⟨((Y : ℝ)^2)⁻¹,by positivity,?_,?_,?_⟩
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity),mul_one,show ((Y : ℝ)^2)^2 = Y^4 by ring,
      mul_comm 4,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast bits_le Y) _
  · rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact (show (w : ℝ) ≤ Y by exact_mod_cast wy).trans (by nlinarith)
  intro m le
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have l : (m : ℝ) ≤ Y := by exact_mod_cast le.trans ny
  exact l.trans (by nlinarith [mul_le_mul_of_nonneg_left large (show 0 ≤ (Y : ℝ) by positivity)])

def budget (k d H B T s : ℕ) (C : ℝ) :=
  Real.log (front k d H B) + 1 + ((2*d : ℕ) : ℝ)*(Real.log (1+k*(C*(T : ℝ)^s))+1)

theorem finite_budget {I : Type} {L : ℕ} {C : ℝ}
    (a : I → Weight S M b D) (hs : Bases S) (int : ∀ i, Integral (a i))
    (hc : ∀ i, avgFactor (a i) ≤ C)
    (v : Fin k → Weight S L b D) (Q : ZPoly (Fin k))
    (src : ∀ j, ∃ i, ∃ r : ℕ, 0 < r ∧ (v j).seq = liftSeq r (a i).seq)
    (deg : Q.totalDegree ≤ d) (h : ∀ s, (Q.coeff s).natDegree ≤ H)
    (bnd : ∀ s i, smallInt B ((Q.coeff s).coeff i)) (pb : 0 < B)
    (ord : 1 + (testSeries v Q).order ≤ (Y : ℕ∞))
    (ha : InDisc α) (ny : N ≤ Y) (large : 1 ≤ (Y : ℝ)*(radiusCost α / 2))
    (zeros : ∀ m ∈ inner S N, ∀ r : K, r^m = α → ∀ y : Fin k → ℂ, Values (series v) r y →
        (fiber r Q).eval₂ embed y = 0) :
    ((inner S N).card : ℝ)*(radiusCost α / 2) ≤ budget k d H B (4*bits Y) (S.card+D) C := by
  have no : (testSeries v Q).order ≠ ⊤ := by intro e; simp [e] at ord
  obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp no
  change (w : ℕ∞) = _ at hw
  rw [← hw] at ord
  have l : 1+w ≤ Y := by exact_mod_cast ord
  obtain ⟨δ,pd,tail,wδ,rad⟩ := radius_fit ha (by omega : 0 < Y) ny (show w ≤ Y by omega) large
  obtain ⟨A,ci,bd,env⟩ := envelope a hs v hc src (by unfold bits; omega : 0 < 4*bits Y) pd tail
  have vi (j : Fin k) : Integral (v j) := by
    obtain ⟨i,r,_,eq⟩ := src j
    intro n
    rw [eq,liftSeq]
    split
    · exact int i _
    exact ⟨0,by simp⟩
  have pos (m : ℕ) (hm : m ∈ inner S N) : 0 < m := by
    obtain ⟨t,rfl⟩ := (Finset.mem_filter.mp hm).2
    exact dil_pos hs t
  have E := two_means v Q deg h bnd pb hw.symm (test_integral v vi Q bnd) ha _ pos pd
    (fun m hm => rad m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le) zeros A ci env
  have pa : 1 ≤ circleAverage A 0 (Real.exp (-δ)) := by
    have H := circleAverage_mono (circleIntegrable_const (1 : ℝ) 0 _) ci (fun z hz => (env z hz).1)
    rwa [circleAverage_const] at H
  exact E.trans (add_le_add (add_le_add le_rfl wδ)
    (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (by linarith) bd) le_rfl) (by positivity)))
end I6B
