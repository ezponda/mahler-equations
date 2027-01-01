import ArticleOne.BEnvelope
noncomputable section
namespace I6B
open ArticleI Metric Real
open scoped Classical
variable {S : Alphabet} {k d H B w M b D : ℕ} {α : K} {δ : ℝ}

theorem point_fiber (P : ZPoly (Fin k)) (r : K) (y : Fin k → ℂ) :
    atPoint P (embed r) y = (fiber r P).eval₂ embed y := by
  induction P using MvPolynomial.induction_on with
  | C p => simp [atPoint,fiber]; exact Polynomial.eval₂_at_apply embed r
  | add p q hp hq => simp [atPoint,map_add,MvPolynomial.eval₂_add] at *
                       ; rw [hp,hq]
  | mul_X p i h => simp [atPoint,fiber,MvPolynomial.eval₂_mul] at *
                    ; simp [h]

theorem test_value (v : Fin k → Weight S M b D) (Q : ZPoly (Fin k))
    {z : ℂ} (hz : ‖z‖ < 1) :
    value (testSeries v Q) z = atPoint Q z (fun i => value (series v i) z) :=
  (test_sum v Q hz).tsum_eq

theorem two_means (v : Fin k → Weight S M b D) (Q : ZPoly (Fin k))
    (deg : Q.totalDegree ≤ d) (h : ∀ s, (Q.coeff s).natDegree ≤ H)
    (bnd : ∀ s i, smallInt B ((Q.coeff s).coeff i)) (pb : 0 < B)
    (ord : (testSeries v Q).order = w) (int : latticeSeries (testSeries v Q))
    (ha : InDisc α) (s : Finset ℕ) (pos : ∀ m ∈ s, 0 < m)
    (pd : 0 < δ) (bound : ∀ m ∈ s, m*δ ≤ radiusCost α / 2)
    (zeros : ∀ m ∈ s, ∀ r : K, r^m = α → ∀ y : Fin k → ℂ, Values (series v) r y →
        (fiber r Q).eval₂ embed y = 0)
    (A : ℂ → ℝ) (ci : CircleIntegrable A 0 (Real.exp (-δ)))
    (env : ∀ z ∈ sphere (0 : ℂ) |Real.exp (-δ)|, 1 ≤ A z ∧
        ∀ j, Real.sqrt ‖value (series v j) z‖ ≤ A z) :
    (s.card : ℝ)*(radiusCost α / 2) ≤ Real.log (front k d H B) + w*δ +
      (2*d : ℕ)*(Real.log (circleAverage A 0 (Real.exp (-δ)))+1) := by
  let f := testSeries v Q
  let G := shiftValue f w
  have conv : Converges f := fun _ hz => (test_sum v Q hz).summable.norm
  have pr := Real.exp_pos (-δ)
  have lt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pd)
  have an := shift_analytic conv w pr.le lt
  have nz : 1 ≤ ‖G 0‖ := by
    rw [show G 0 = _ from shift_zero f w]
    apply int_norm int
    have ne : f ≠ 0 := by intro z; change f.order = _ at ord; simp [z] at ord
    have E := PowerSeries.coeff_order ne
    change f.order = _ at ord
    simpa [ord] using E
  have zero (m : ℕ) (hm : m ∈ s) (r : K) (hr : r^m = α) : G (embed r) = 0 := by
    have inside := root_disc (pos m hm) ha hr
    have E := test_value v Q inside.2
    rw [value_factor ord _ ((conv _ inside.2).of_norm),point_fiber,
      zeros m hm r hr (fun j => value (series v j) (embed r)) (fun j => ((v j).converges _ inside.2).of_norm.hasSum)] at E
    exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero _ ((map_ne_zero_iff embed embed.injective).mpr inside.1))
  apply (root_lower ha s pos bound G an nz zero).trans
  have pc : 1 ≤ front k d H B := by
    unfold front
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      (one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast pb))
  have pexp := Real.one_le_exp_iff.mpr (show 0 ≤ (w : ℝ)*δ by positivity)
  rw [← Real.log_exp ((w : ℝ)*δ),← Real.log_mul (by linarith : front k d H B ≠ 0)
    (Real.exp_pos _).ne']
  apply log_envelope _ (one_le_mul_of_one_le_of_one_le pc pexp) ci
    (show MeromorphicOn G (sphere 0 |Real.exp (-δ)|) from fun z hz => an.meromorphicOn z (sphere_subset_closedBall hz)).circleIntegrable_log_norm
  intro z hz
  obtain ⟨p,e⟩ := env z hz
  refine ⟨p,?_⟩
  rw [mem_sphere,dist_zero_right,abs_of_pos pr] at hz
  have l := hz.trans_lt lt
  have E := atPoint_bound Q deg h bnd z l.le _ p e
  rw [← test_value v Q l,value_factor ord _ ((conv _ l).of_norm),norm_mul,norm_pow,hz,← Real.exp_nat_mul,
    mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at E
  rw [mul_comm (front _ _ _ _),mul_assoc]
  exact E
end I6B
