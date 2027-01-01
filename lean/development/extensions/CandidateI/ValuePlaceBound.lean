import CandidateI.ValuePlaceDefs
import ArticleOne.BRadius
import ArticleOne.I4ContactoFiniteNorm

/-!
# Corollary 15.4 (`valfinite`): the bound at a finite place

The second half of the printed proof of Corollary 15.4.

* `division`: over a complete ultrametric field, if `∑ aₙ σⁿ = 0` at every point of a finite set
  `Z` of points of norm `< 1` and `‖aₙ‖ ≤ 1`, then `‖a₀‖ ≤ ∏_{σ ∈ Z} ‖σ‖` (successive division by
  the factors `z - σ`, keeping the coefficients in the valuation ring).
* `coeff_bound`: for the test series `G = testSeries v Q` (integer coefficients) vanishing at all
  `r` with `r ^ m = α`, `m ∈ s`, the first nonzero coefficient `c_w` satisfies
  `‖φ c_w‖ ≤ ‖φ α‖ ^ |s|`.
* `upper_mean`: the complex mean of `G / z ^ w` on the circle, with no zeros dropped:
  `log |c_w| ≤ log front + w δ + 2 d (log avg + 1)`.
* `place_budget`: the φ-version of `I6B.finite_budget`, at the rate `λ / c` where
  `λ = -log ‖φ α‖` and `‖n‖ ≥ n ^ (-c)` for positive integers `n` (`c = [E:ℚ]` at a finite place).
-/

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI I6B I6B.Elim MvPolynomial Metric
open scoped Classical

section Division
variable {Ω : Type} [NormedField Ω]

theorem bounded_summable {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {ρ : Ω} (hρ : ‖ρ‖ < 1) :
    Summable (fun n => ‖a n * ρ^n‖) :=
  (summable_geometric_of_lt_one (norm_nonneg ρ) hρ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha n))

/-- The coefficients of the quotient by `z - ρ`. -/
def quot (a : ℕ → Ω) (ρ : Ω) (i : ℕ) : Ω := ∑' j, a (i+1+j) * ρ^j

theorem quot_norm [IsUltrametricDist Ω] {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {ρ : Ω} (hρ : ‖ρ‖ < 1) (i : ℕ) :
    ‖quot a ρ i‖ ≤ 1 :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun j => by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (ha _) (pow_le_one₀ (norm_nonneg _) hρ.le) (pow_nonneg (norm_nonneg _) _)
      zero_le_one).trans_eq (mul_one 1)

/-- Splitting off the first term of a series. -/
theorem split [CompleteSpace Ω] {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {σ : Ω} (hσ : ‖σ‖ < 1) :
    ∑' n, a n * σ^n = a 0 + σ * ∑' n, a (n+1) * σ^n := by
  rw [(bounded_summable ha hσ).of_norm.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_one]
  congr 1
  apply tsum_congr
  intro n
  ring

theorem quot_step [CompleteSpace Ω] {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {ρ : Ω} (hρ : ‖ρ‖ < 1) (i : ℕ) :
    quot a ρ i = a (i+1) + ρ * quot a ρ (i+1) := by
  have h := split (a := fun j => a (i+1+j)) (fun j => ha _) hρ
  simp only [add_zero] at h
  rw [quot, h, quot]
  congr 3
  funext j
  congr 2
  omega

theorem head_split [CompleteSpace Ω] {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {ρ : Ω} (hρ : ‖ρ‖ < 1) :
    ∑' n, a n * ρ^n = a 0 + ρ * quot a ρ 0 := by
  rw [split ha hρ, quot]
  congr 3
  funext j
  congr 2
  omega

/-- Division by `z - ρ` at the level of values. -/
theorem quot_value [CompleteSpace Ω] [IsUltrametricDist Ω] {a : ℕ → Ω} (ha : ∀ n, ‖a n‖ ≤ 1) {ρ σ : Ω} (hρ : ‖ρ‖ < 1) (hσ : ‖σ‖ < 1)
    (z : ∑' n, a n * ρ^n = 0) :
    ∑' n, a n * σ^n = (σ - ρ) * ∑' n, quot a ρ n * σ^n := by
  have hb := quot_norm ha hρ
  have a0 : a 0 = -(ρ * quot a ρ 0) := by
    rw [head_split ha hρ] at z
    exact eq_neg_of_add_eq_zero_left z
  have step (n : ℕ) : a (n+1) * σ^n = quot a ρ n * σ^n - ρ * (quot a ρ (n+1) * σ^n) := by
    rw [quot_step ha hρ n]
    ring
  have sb := (bounded_summable hb hσ).of_norm
  have sb' : Summable (fun n => quot a ρ (n+1) * σ^n) :=
    (bounded_summable (fun n => hb (n+1)) hσ).of_norm
  rw [split ha hσ, tsum_congr step, Summable.tsum_sub sb (sb'.mul_left ρ), tsum_mul_left,
    split hb hσ, a0]
  ring

/-- **Division lemma.** -/
theorem division [CompleteSpace Ω] [IsUltrametricDist Ω] (Z : Finset Ω) :
    ∀ a : ℕ → Ω, (∀ n, ‖a n‖ ≤ 1) → (∀ σ ∈ Z, ‖σ‖ < 1) → (∀ σ ∈ Z, ∑' n, a n * σ^n = 0) →
      ‖a 0‖ ≤ ∏ σ ∈ Z, ‖σ‖ := by
  induction Z using Finset.induction_on with
  | empty =>
    intro a ha _ _
    simpa using ha 0
  | insert ρ Z nm ih =>
    intro a ha hZ zero
    have hρ := hZ ρ (Finset.mem_insert_self ρ Z)
    have zρ := zero ρ (Finset.mem_insert_self ρ Z)
    have b := ih (quot a ρ) (quot_norm ha hρ) (fun σ h => hZ σ (Finset.mem_insert_of_mem h))
      (fun σ h => by
        have E := quot_value ha hρ (hZ σ (Finset.mem_insert_of_mem h)) zρ
        rw [zero σ (Finset.mem_insert_of_mem h)] at E
        have ne : σ - ρ ≠ 0 := sub_ne_zero.mpr (fun e => nm (e ▸ h))
        exact (mul_eq_zero.mp E.symm).resolve_left ne)
    have a0 : a 0 = -(ρ * quot a ρ 0) := by
      rw [head_split ha hρ] at zρ
      exact eq_neg_of_add_eq_zero_left zρ
    rw [Finset.prod_insert nm, a0, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

end Division

section Series
variable {Ω : Type} [NormedField Ω]
variable {S : Alphabet} {k L b D w : ℕ} {α : K}

open I4Descenso.Specialization in
theorem term_add (φ : K →+* Ω) (f g : Series) (z : Ω) (n : ℕ) :
    term φ (f+g) z n = term φ f z n + term φ g z n := by
  simp [I4Descenso.Specialization.term, add_mul]

open I4Descenso.Specialization in
/-- The φ-version of `I6B.test_sum` at a point `φ r`, with absolute convergence. -/
theorem test_value_at [CompleteSpace Ω] (φ : K →+* Ω) (v : Fin k → Weight S L b D) (r : K) (y : Fin k → Ω)
    (hy : ∀ j, HasSum (term φ (series v j) (φ r)) (y j))
    (ay : ∀ j, Summable (fun n => ‖term φ (series v j) (φ r) n‖)) (Q : ZPoly (Fin k)) :
    HasSum (term φ (testSeries v Q) (φ r)) ((fiber r Q).eval₂ φ y) ∧
      Summable (fun n => ‖term φ (testSeries v Q) (φ r) n‖) := by
  unfold testSeries
  induction Q using MvPolynomial.induction_on with
  | C P =>
    rw [MvPolynomial.map_C, MvPolynomial.eval_C]
    simp only [I6B.fiber, MvPolynomial.map_C, MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    exact ⟨polynomialSum φ P r, polynomialAbs φ P (φ r)⟩
  | add P Q hp hq =>
    rw [map_add, map_add]
    simp only [I6B.fiber, map_add, MvPolynomial.eval₂_add] at hp hq ⊢
    refine ⟨(hp.1.add hq.1).congr_fun fun n => term_add φ _ _ _ n, ?_⟩
    exact (hp.2.add hq.2).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [term_add]; exact norm_add_le _ _)
  | mul_X P i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X]
    simp only [I6B.fiber, map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X] at hp ⊢
    refine ⟨productSum φ hp.1 (hy i) hp.2 (ay i), ?_⟩
    rw [productTerms φ]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm hp.2 (ay i)

theorem int_le_one [IsUltrametricDist Ω] (φ : K →+* Ω) {x : K}
    (h : x ∈ (Int.castRingHom K).range) : ‖φ x‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := h
  simpa using IsUltrametricDist.norm_intCast_le_one Ω z

theorem root_small (φ : K →+* Ω) (hα : PDisc φ α) {m : ℕ} (hm : 0 < m) {r : K} (hr : r^m = α) :
    φ r ≠ 0 ∧ ‖φ r‖ < 1 := by
  constructor
  · rw [map_ne_zero_iff φ φ.injective]
    intro z
    apply hα.1
    rw [← hr, z, zero_pow hm.ne']
  by_contra! bad
  have H := hα.2
  rw [← hr, map_pow, norm_pow] at H
  exact H.not_ge (one_le_pow₀ bad)

theorem roots_prod (φ : K →+* Ω) (hα : PDisc φ α) {m : ℕ} (hm : 0 < m) :
    ∏ r ∈ Polynomial.nthRootsFinset m α, ‖φ r‖ = ‖φ α‖ := by
  have E : (∏ r ∈ Polynomial.nthRootsFinset m α, ‖φ r‖)^m = ‖φ α‖^m := by
    rw [← Finset.prod_pow]
    have h (r : K) (hr : r ∈ Polynomial.nthRootsFinset m α) : ‖φ r‖^m = ‖φ α‖ := by
      rw [← norm_pow, ← map_pow, (Polynomial.mem_nthRootsFinset hm α).mp hr]
    rw [Finset.prod_congr rfl h, Finset.prod_const, roots_card hm hα.1]
  exact (pow_left_inj₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    hm.ne').mp E

theorem roots_disjoint (φ : K →+* Ω) (hα : PDisc φ α) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ne : m ≠ n) :
    Disjoint ((Polynomial.nthRootsFinset m α).image φ)
      ((Polynomial.nthRootsFinset n α).image φ) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨r, p, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨s, q, e⟩ := Finset.mem_image.mp h2
  obtain rfl := φ.injective e
  have P := (Polynomial.mem_nthRootsFinset hm α).mp p
  have Q := (Polynomial.mem_nthRootsFinset hn α).mp q
  have H := root_small φ hα hm P
  have eq := congrArg (fun x => ‖φ x‖) (P.trans Q.symm)
  simp only [map_pow, norm_pow] at eq
  exact ne ((pow_right_strictAnti₀ (norm_pos_iff.mpr H.1) H.2).injective eq)

open I4Descenso.Specialization in
/-- **The bound for the first coefficient at the finite place**: `|c_w|_v ≤ |α|_v ^ J`. -/
theorem coeff_bound [CompleteSpace Ω] [IsUltrametricDist Ω] (φ : K →+* Ω) (hα : PDisc φ α)
    (v : Fin k → Weight S L b D) (vi : ∀ j, Integral (v j)) (Q : ZPoly (Fin k))
    (int : latticeSeries (testSeries v Q)) (ord : (testSeries v Q).order = w)
    (s : Finset ℕ) (pos : ∀ m ∈ s, 0 < m)
    (zeros : ∀ m ∈ s, ∀ r : K, r^m = α → ∀ y : Fin k → Ω, PValues φ (series v) r y →
        (fiber r Q).eval₂ φ y = 0) :
    ‖φ (PowerSeries.coeff w (testSeries v Q))‖ ≤ ‖φ α‖ ^ s.card := by
  let f := testSeries v Q
  let a : ℕ → Ω := fun n => φ (PowerSeries.coeff (n+w) f)
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := int_le_one φ (int _)
  let Z := s.biUnion (fun m => (Polynomial.nthRootsFinset m α).image φ)
  have mem (σ : Ω) (h : σ ∈ Z) : ∃ m ∈ s, ∃ r : K, r^m = α ∧ φ r = σ := by
    obtain ⟨m, hm, h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h'
    exact ⟨m, hm, r, (Polynomial.mem_nthRootsFinset (pos m hm) α).mp hr, rfl⟩
  have small (σ : Ω) (h : σ ∈ Z) : ‖σ‖ < 1 := by
    obtain ⟨m, hm, r, hr, rfl⟩ := mem σ h
    exact (root_small φ hα (pos m hm) hr).2
  have vanish (σ : Ω) (h : σ ∈ Z) : ∑' n, a n * σ^n = 0 := by
    obtain ⟨m, hm, r, hr, rfl⟩ := mem σ h
    have R := root_small φ hα (pos m hm) hr
    have wi (j : Fin k) (n : ℕ) : ‖φ (PowerSeries.coeff n (series v j))‖ ≤ 1 := by
      obtain ⟨t, ht⟩ := vi j n
      simp only [I6B.series, PowerSeries.coeff_mk, ht, map_natCast]
      exact IsUltrametricDist.norm_natCast_le_one Ω t
    have ay (j : Fin k) : Summable (fun n => ‖term φ (series v j) (φ r) n‖) :=
      bounded_summable (wi j) R.2
    let y : Fin k → Ω := fun j => ∑' n, term φ (series v j) (φ r) n
    have hy (j : Fin k) : HasSum (term φ (series v j) (φ r)) (y j) := (ay j).of_norm.hasSum
    have T := test_value_at φ v r y hy ay Q
    rw [zeros m hm r hr y hy] at T
    have lo : ∑ i ∈ Finset.range w, term φ f (φ r) i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have H : (i : ℕ∞) < f.order := by rw [ord]; exact_mod_cast Finset.mem_range.mp hi
      simp [I4Descenso.Specialization.term, PowerSeries.coeff_of_lt_order i H]
    have sh := (hasSum_nat_add_iff' w).mpr T.1
    rw [lo, sub_zero] at sh
    have sh' := sh.mul_left ((φ r)^w)⁻¹
    rw [mul_zero] at sh'
    apply HasSum.tsum_eq
    refine sh'.congr_fun ?_
    intro n
    simp only [I4Descenso.Specialization.term, a, f, pow_add]
    field_simp [pow_ne_zero w R.1]
  have Dv := division Z a ha small vanish
  have P : ∏ σ ∈ Z, ‖σ‖ = ‖φ α‖ ^ s.card := by
    rw [Finset.prod_biUnion (fun m hm n hn ne => roots_disjoint φ hα (pos m hm) (pos n hn) ne)]
    rw [Finset.prod_congr rfl (fun m hm => by
      rw [Finset.prod_image (φ.injective.injOn), roots_prod φ hα (pos m hm)])]
    exact Finset.prod_const _
  simpa [a, P] using Dv

end Series

section Complex
open Real
variable {S : Alphabet} {k d H B w M b D : ℕ} {δ : ℝ}

theorem log_le_average {R : ℝ} {f : ℂ → ℂ} (p : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|)) (nz : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  rw [hf.circleAverage_log_norm p.ne' nz]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  change 0 ≤ (MeromorphicOn.divisor f (closedBall 0 |R|) z : ℝ) * charge R z
  by_cases hs : MeromorphicOn.divisor f (closedBall 0 |R|) z = 0
  · simp [hs]
  have mem := (MeromorphicOn.divisor f (closedBall 0 |R|)).supportWithinDomain hs
  have h0 : 0 ≤ MeromorphicOn.divisor f (closedBall 0 |R|) z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  exact mul_nonneg (by exact_mod_cast h0) (charge_pos p z mem)

/-- `I6B.two_means` with no zeros dropped: the upper bound for `log |c_w|`. -/
theorem upper_mean (v : Fin k → Weight S M b D) (Q : ZPoly (Fin k))
    (deg : Q.totalDegree ≤ d) (h : ∀ s, (Q.coeff s).natDegree ≤ H)
    (bnd : ∀ s i, smallInt B ((Q.coeff s).coeff i)) (pb : 0 < B)
    (ord : (testSeries v Q).order = w) (pd : 0 < δ)
    (A : ℂ → ℝ) (ci : CircleIntegrable A 0 (Real.exp (-δ)))
    (env : ∀ z ∈ sphere (0 : ℂ) |Real.exp (-δ)|, 1 ≤ A z ∧
        ∀ j, Real.sqrt ‖value (series v j) z‖ ≤ A z) :
    Real.log ‖embed (PowerSeries.coeff w (testSeries v Q))‖ ≤ Real.log (front k d H B) + w*δ +
      (2*d : ℕ)*(Real.log (circleAverage A 0 (Real.exp (-δ)))+1) := by
  let f := testSeries v Q
  let G := shiftValue f w
  have conv : Converges f := fun _ hz => (test_sum v Q hz).summable.norm
  have pr := Real.exp_pos (-δ)
  have lt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pd)
  have an := shift_analytic conv w pr.le lt
  have nz : G 0 ≠ 0 := by
    rw [show G 0 = _ from shift_zero f w]
    have ne : f ≠ 0 := by intro z; change f.order = _ at ord; simp [z] at ord
    have E := PowerSeries.coeff_order ne
    change f.order = _ at ord
    simp only [ord] at E
    exact (map_ne_zero_iff embed embed.injective).mpr (by simpa using E)
  rw [← shift_zero f w]
  apply (log_le_average pr an nz).trans
  have pc : 1 ≤ front k d H B := by
    unfold front
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      (one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast pb))
  have pexp := Real.one_le_exp_iff.mpr (show 0 ≤ (w : ℝ)*δ by positivity)
  rw [← Real.log_exp ((w : ℝ)*δ),← Real.log_mul (by linarith : front k d H B ≠ 0)
    (Real.exp_pos _).ne']
  apply log_envelope _ (one_le_mul_of_one_le_of_one_le pc pexp) ci
    (show MeromorphicOn G (sphere 0 |Real.exp (-δ)|) from fun z hz =>
      an.meromorphicOn z (sphere_subset_closedBall hz)).circleIntegrable_log_norm
  intro z hz
  obtain ⟨p,e⟩ := env z hz
  refine ⟨p,?_⟩
  rw [mem_sphere,dist_zero_right,abs_of_pos pr] at hz
  have l := hz.trans_lt lt
  have E := atPoint_bound Q deg h bnd z l.le _ p e
  rw [← test_value v Q l,value_factor ord _ ((conv _ l).of_norm),norm_mul,norm_pow,hz,
    ← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at E
  rw [mul_comm (front _ _ _ _),mul_assoc]
  exact E

end Complex

section Budget
open Real
variable {Ω : Type} [NormedField Ω]
variable {S : Alphabet} {k d H B M b D N Y : ℕ} {α : K}

/-- The cost `λ / c` of the point at the place, with `λ = -log ‖φ α‖`. -/
def placeRate (φ : K →+* Ω) (α : K) (c : ℕ) : ℝ := -Real.log ‖φ α‖ / c

theorem placeRate_pos (φ : K →+* Ω) (hα : PDisc φ α) {c : ℕ} (pc : 0 < c) :
    0 < placeRate φ α c := by
  have nz : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hα.1)
  exact div_pos (neg_pos.mpr (Real.log_neg nz hα.2)) (by exact_mod_cast pc)

theorem norm_int_natAbs {R : Type} [NormedRing R] (z : ℤ) :
    ‖(z : R)‖ = ‖(z.natAbs : R)‖ := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

/-- The lower bound `J λ / c ≤ log |c_w|` from `|c_w|_v ≤ |α|_v ^ J` and `|n|_v ≥ n ^ (-c)`. -/
theorem log_lower (φ : K →+* Ω) (hα : PDisc φ α) {c : ℕ} (pc : 0 < c)
    (natb : ∀ n : ℕ, 0 < n → ((n : ℝ)^c)⁻¹ ≤ ‖(n : Ω)‖) {J n : ℕ} (hn : 0 < n)
    (le : ‖(n : Ω)‖ ≤ ‖φ α‖ ^ J) : (J : ℝ) * placeRate φ α c ≤ Real.log n := by
  have nz : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hα.1)
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have E := Real.log_le_log (by positivity) ((natb n hn).trans le)
  rw [Real.log_inv, Real.log_pow, Real.log_pow] at E
  have pc' : (0 : ℝ) < c := by exact_mod_cast pc
  rw [placeRate, mul_div_assoc', div_le_iff₀ pc']
  nlinarith

/-- **The φ-version of `I6B.finite_budget`** at a finite place. -/
theorem place_budget [CompleteSpace Ω] [IsUltrametricDist Ω] {I : Type} {L : ℕ} {C : ℝ}
    (a : I → Weight S M b D) (hs : Bases S) (int : ∀ i, Integral (a i))
    (hc : ∀ i, avgFactor (a i) ≤ C)
    (v : Fin k → Weight S L b D) (Q : ZPoly (Fin k))
    (src : ∀ j, ∃ i, ∃ r : ℕ, 0 < r ∧ (v j).seq = liftSeq r (a i).seq)
    (deg : Q.totalDegree ≤ d) (h : ∀ s, (Q.coeff s).natDegree ≤ H)
    (bnd : ∀ s i, smallInt B ((Q.coeff s).coeff i)) (pb : 0 < B)
    (ord : 1 + (testSeries v Q).order ≤ (Y : ℕ∞))
    (φ : K →+* Ω) (hα : PDisc φ α) {c : ℕ} (pc : 0 < c)
    (natb : ∀ n : ℕ, 0 < n → ((n : ℝ)^c)⁻¹ ≤ ‖(n : Ω)‖)
    (zeros : ∀ m ∈ inner S N, ∀ r : K, r^m = α → ∀ y : Fin k → Ω, PValues φ (series v) r y →
        (fiber r Q).eval₂ φ y = 0) :
    ((inner S N).card : ℝ) * placeRate φ α c ≤ budget k d H B (4*I6B.bits Y) (S.card+D) C := by
  have no : (testSeries v Q).order ≠ ⊤ := by intro e; simp [e] at ord
  obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp no
  change (w : ℕ∞) = _ at hw
  rw [← hw] at ord
  have l : 1+w ≤ Y := by exact_mod_cast ord
  have py : 0 < Y := by omega
  have p : (1:ℝ) ≤ Y := by exact_mod_cast py
  let δ : ℝ := ((Y : ℝ)^2)⁻¹
  have pd : 0 < δ := by positivity
  have tail : 1 ≤ δ^2*(2:ℝ)^(4*I6B.bits Y) := by
    change 1 ≤ (((Y : ℝ)^2)⁻¹)^2*(2:ℝ)^(4*I6B.bits Y)
    rw [inv_pow,le_inv_mul_iff₀ (by positivity),mul_one,show ((Y : ℝ)^2)^2 = Y^4 by ring,
      mul_comm 4,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast I6B.bits_le Y) _
  have wδ : w*δ ≤ 1 := by
    change (w : ℝ)*((Y : ℝ)^2)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact (show (w : ℝ) ≤ Y by exact_mod_cast (show w ≤ Y by omega)).trans (by nlinarith)
  obtain ⟨A,ci,bd,env⟩ := envelope a hs v hc src (by unfold I6B.bits; omega : 0 < 4*I6B.bits Y) pd tail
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
  have lat := test_integral v vi Q bnd
  have E := upper_mean v Q deg h bnd pb hw.symm pd A ci env
  have pa : 1 ≤ circleAverage A 0 (Real.exp (-δ)) := by
    have H := circleAverage_mono (circleIntegrable_const (1 : ℝ) 0 _) ci (fun z hz => (env z hz).1)
    rwa [circleAverage_const] at H
  have up := E.trans (add_le_add (add_le_add le_rfl wδ)
    (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (by linarith) bd) le_rfl)
      (by positivity)))
  obtain ⟨z,hz⟩ := lat w
  change (z : K) = _ at hz
  have ne : PowerSeries.coeff w (testSeries v Q) ≠ 0 := by
    have nf : testSeries v Q ≠ 0 := by intro e; simp [e] at hw
    have E := PowerSeries.coeff_order nf
    rw [← hw] at E
    simpa using E
  have zn : z ≠ 0 := by intro e; exact ne (by rw [← hz,e,Int.cast_zero])
  have hn : 0 < z.natAbs := Int.natAbs_pos.mpr zn
  have cb := coeff_bound φ hα v vi Q lat hw.symm _ pos zeros
  rw [← hz, map_intCast, norm_int_natAbs] at cb
  have lo := log_lower φ hα pc natb hn cb
  rw [← hz, map_intCast, norm_int_natAbs, Complex.norm_natCast] at up
  exact lo.trans up

end Budget

section Finite
variable {E : Type} [Field E] [NumberField E]

/-- The evaluation field of a finite place is ultrametric. -/
theorem finite_ultra (v : NumberField.FinitePlace E) :
    IsUltrametricDist (I4Descenso.evaluationField (.inr v : I4Descenso.Place E)) :=
  isUltrametricDist_iff_forall_norm_natCast_le_one.mpr fun m => by
    rw [I4Contacto.evaluationNormNat]
    exact (I4Contacto.finitePlaceNatBounds v m).1

/-- The integers at a finite place: `|n|_v ≥ n ^ (-[E:ℚ])`. -/
theorem finite_natb (v : NumberField.FinitePlace E) (n : ℕ) (hn : 0 < n) :
    ((n : ℝ)^Module.finrank ℚ E)⁻¹ ≤
      ‖(n : I4Descenso.evaluationField (.inr v : I4Descenso.Place E))‖ := by
  rw [I4Contacto.evaluationNormNat]
  exact (I4Contacto.finitePlaceNatBounds v n).2 hn

end Finite

end CandidateI.ValuePlace
