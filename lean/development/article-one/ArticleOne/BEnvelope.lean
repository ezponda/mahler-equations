import ArticleOne.BCharges
noncomputable section
namespace I6B
open ArticleI Real Metric
open scoped Classical
variable {S : Alphabet} {M b D T k L : ℕ} {R δ : ℝ} {I : Type} [Fintype I]

def avgFactor (a : Weight S M b D) :=
  Real.sqrt (a.massBound * tailConstant D) + 2 * Real.sqrt ((M*prodBase S : ℕ)*a.massBound : ℝ)

theorem major_upper (a : Weight S M b D) (hs : Bases S) {j : ℕ} (pj : 0 < j)
    (p : 0 ≤ R) (h : R < 1) (pt : 0 < T) :
    circleAverage (major a T j) 0 R ≤ avgFactor a * (T : ℝ)^(S.card+D) := by
  rw [(major_mean a hs pj p h).2,avgFactor,add_mul]
  have one : (1 : ℝ) ≤ T := by exact_mod_cast pt
  apply add_le_add
  · exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ one)
  rw [massRoot,← mul_assoc _ a.massBound,Real.sqrt_mul' _ (show (0:ℝ) ≤ (T : ℝ)^D by positivity),pow_add]
  have H : Real.sqrt ((T : ℝ)^D) ≤ (T : ℝ)^D :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [one_le_pow₀ (n := D) one]⟩
  have E : ((cube S T).card : ℝ) ≤ (T : ℝ)^S.card := by exact_mod_cast cube_size S T
  apply le_trans (b := (T : ℝ)^S.card *
    (Real.sqrt ((M*prodBase S : ℕ)*a.massBound : ℝ) * (T : ℝ)^D * 2))
  · gcongr
  exact le_of_eq (by ring)

omit [Fintype I] in
theorem envelope (a : I → Weight S M b D) (hs : Bases S)
    (v : Fin k → Weight S L b D) {C : ℝ} (hc : ∀ i, avgFactor (a i) ≤ C)
    (src : ∀ j, ∃ i, ∃ r : ℕ, 0 < r ∧ (v j).seq = liftSeq r (a i).seq)
    (pt : 0 < T) (pd : 0 < δ) (h : 1 ≤ δ^2*(2:ℝ)^T) :
    ∃ A : ℂ → ℝ, CircleIntegrable A 0 (Real.exp (-δ)) ∧
      circleAverage A 0 (Real.exp (-δ)) ≤ 1+k*(C*(T : ℝ)^(S.card+D)) ∧
      ∀ z ∈ sphere (0 : ℂ) |Real.exp (-δ)|, 1 ≤ A z ∧
        ∀ j, Real.sqrt ‖value (series v j) z‖ ≤ A z := by
  choose i r p eq using src
  let f := fun j => major (a (i j)) T (r j)
  have pr := (Real.exp_pos (-δ)).le
  have lt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pd)
  have ci (j : Fin k) (_ : j ∈ Finset.univ) : CircleIntegrable (f j) 0 (Real.exp (-δ)) :=
    (major_mean _ hs (p j) pr lt).1
  refine ⟨(fun _ => 1) + ∑ j, f j,(circleIntegrable_const _ _ _).add (CircleIntegrable.sum _ ci),?_,?_⟩
  · rw [circleAverage_add (circleIntegrable_const _ _ _) (CircleIntegrable.sum _ ci),
      circleAverage_const,circleAverage_sum ci]
    apply add_le_add le_rfl
    have H (j : Fin k) (_ : j ∈ Finset.univ) :
        circleAverage (f j) 0 (Real.exp (-δ)) ≤ C*(T : ℝ)^(S.card+D) :=
      (major_upper _ hs (p j) pr lt pt).trans (mul_le_mul_of_nonneg_right (hc _) (by positivity))
    simpa using Finset.sum_le_sum H
  intro z hz
  rw [mem_sphere,dist_zero_right,abs_of_nonneg pr] at hz
  have E (j : Fin k) : Real.sqrt ‖value (series v j) z‖ ≤ f j z := by
    have le : ‖z^(r j)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hz.trans_lt lt) (p j).ne'
    have S : HasSum (terms (a (i j)).seq (z^(r j))) (value (series v j) z) := by
      have u : Summable (terms (a (i j)).seq (z^(r j))) := by
        rw [show terms (a (i j)).seq (z^r j) = term (PowerSeries.mk (a (i j)).seq) (z^r j) by funext n; simp [term,terms]]; exact ((a (i j)).converges _ le).of_norm
      have W : HasSum (terms (liftSeq (r j) (a (i j)).seq) z) (value (series v j) z) := by
        rw [← eq]
        rw [show terms (v j).seq z = term (PowerSeries.mk (v j).seq) z by funext n; simp [term,terms]]; exact ((v j).converges z (hz.trans_lt lt)).of_norm.hasSum
      rw [← (dilate_sum (p j) _ u.hasSum).unique W]; exact u.hasSum
    exact major_bound _ hs pt pd h hz.le (p j) S
  simp only [Pi.add_apply,Finset.sum_apply]
  have nn (j : Fin k) (_ : j ∈ Finset.univ) := (Real.sqrt_nonneg _).trans (E j)
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg nn), fun j =>
    (E j).trans ((Finset.single_le_sum nn (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))⟩
end I6B
