import CandidateI.Sections.InfiniteTrace
import CandidateI.Printed.FaceExamples
import CandidateI.Trace.NoCover
import CandidateI.Width
import ArticleOne.BInfinite
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Article I, Section 17, "A three-prime family"

The weight `ν_2 ν_3 ν_5`, with the symbol `∏_{p ∈ {2,3,5}} X_p/(1 - X_p)` at `z/(1 - z)`.

* `weight_not_face`: the support condition of Theorem 2.8 fails for every face and every distinguished prime.
* `interior_infinite`: the interior directions with a small share of one prime.
* `region_sub`, `region_area`: a region `x ≥ b` of the triangle lies in the image of the triangle by
  `y ↦ b + (1 - ‖b‖₁) y`, so its relative area is at most `(1 - ‖b‖₁)²`.
* `denominator_span`: the support of `∏_p (1 - X_p)` spans three dimensions.
* `value_transcendental`: Theorem B for the single weight `ν_2 ν_3 ν_5`.
* `three_prime_family`: the statement of the paragraph.
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators MeasureTheory
open CandidateI.Thin CandidateI.Thin.Final
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover CandidateI.Trace.Examples
open scoped Classical

namespace CandidateI.Sections
noncomputable section

theorem prod_three {M : Type} [CommMonoid M] (f : three → M) : ∏ i, f i = f p2 * (f p3 * f p5) := by
  rw [three_univ, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]

/-- The list of the single symbol `∏_{p ∈ {2,3,5}} X_p/(1 - X_p)` at the seed `z/(1 - z)`. -/
def weightList : Unit → (({some Cons.labelOne} : Labels) : Type) → RowRing three :=
  column (some Cons.labelOne) fun _ : Unit => weightSymbol three

/-! ### Theorem 2.8 -/

/-- The support condition of Theorem 2.8 fails for the face of `p` and `q`, the distinguished prime `p`, all
constants and all finite families of bases. -/
theorem weight_not_face {p q : three} (pq : p ≠ q) {c Γ : ℝ} (hc : 0 < c) (hΓ : 1 ≤ Γ) {k : ℕ}
    (b : Fin k → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ listSupport weightList,
      (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) ∨
      ∃ (i : Fin k) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  intro cond
  obtain ⟨r, pr, qr⟩ : ∃ r : three, p ≠ r ∧ q ≠ r := by
    have h23 : p2 ≠ p3 := by simp
    have h25 : p2 ≠ p5 := by simp
    have h35 : p3 ≠ p5 := by simp
    rcases three_cases p with rfl | rfl | rfl <;> rcases three_cases q with rfl | rfl | rfl <;>
      first
      | exact absurd rfl pq
      | exact ⟨p2, h23.symm, h25.symm⟩
      | exact ⟨p2, h25.symm, h23.symm⟩
      | exact ⟨p3, h23, h35.symm⟩
      | exact ⟨p3, h35.symm, h23⟩
      | exact ⟨p5, h25, h35⟩
      | exact ⟨p5, h35, h25⟩
  let a : ℕ → three →₀ ℕ := fun k => Finsupp.equivFunOnFinite.symm fun ℓ => if ℓ = p then k else k ^ 2
  have val (k : ℕ) (ℓ : three) : a k ℓ = if ℓ = p then k else k ^ 2 := rfl
  refine CandidateI.Printed.not_face three_prime (φ := r) pq pr qr (insert 1 (listSupport weightList)) a
    (fun k => by rw [val, ite_eq_left rfl]) (fun k => by rw [val, ite_eq_right pr.symm]) (fun k => ?_)
    (fun k => ?_) hc hΓ b hb ?_
  · rw [val, ite_eq_right pr.symm]
    exact Nat.le_self_pow two_ne_zero k
  · rcases k with _ | k
    · refine Or.inl ?_
      have z : a 0 = 0 := by
        ext ℓ
        rw [val]
        split_ifs <;> rfl
      rw [z]
      simp [index]
    · refine Or.inr ?_
      rw [weightList, (weight_limiting three_prime).1]
      refine ⟨a (k + 1), fun ℓ => ?_, rfl⟩
      rw [val]
      split_ifs
      · exact Nat.succ_pos k
      · exact Nat.one_le_pow _ _ (Nat.succ_pos k)
  · rintro s (rfl | hs)
    · left
      simpa using hΓ
    · exact cond s hs

/-- The interior directions with a share of `p` below `c` are infinitely many. -/
theorem interior_infinite (p : three) {c : ℝ} (hc : 0 < c) :
    {x ∈ Fam.simplex three | (∀ ℓ, 0 < x ℓ) ∧ x p < c}.Infinite := by
  let δ : ℕ → ℝ := fun n => min c 1 / (2 * (n + 1))
  have m0 : 0 < min c 1 := lt_min hc one_pos
  have d0 (n : ℕ) : 0 < δ n := div_pos m0 (by positivity)
  have dh (n : ℕ) : δ n ≤ min c 1 / 2 := by
    refine div_le_div_of_nonneg_left m0.le two_pos ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have dc (n : ℕ) : δ n < c := by linarith [dh n, min_le_left c 1]
  have d1 (n : ℕ) : δ n < 1 := by linarith [dh n, min_le_right c 1]
  refine Set.infinite_of_injective_forall_mem
    (f := fun n (ℓ : three) => if ℓ = p then δ n else (1 - δ n) / 2) ?_ fun n => ?_
  · intro m n h
    have h : (if p = p then δ m else (1 - δ m) / 2) = if p = p then δ n else (1 - δ n) / 2 := congrFun h p
    rw [ite_eq_left rfl, ite_eq_left rfl] at h
    have h1 : (2 : ℝ) * (m + 1) = 2 * (n + 1) := by
      have e : (min c 1)⁻¹ * δ m = (min c 1)⁻¹ * δ n := by rw [h]
      simp only [δ, div_eq_mul_inv, inv_mul_cancel_left₀ m0.ne'] at e
      exact inv_injective e
    exact_mod_cast (by linarith : (m : ℝ) = n)
  · have pos : ∀ ℓ, 0 < (if ℓ = p then δ n else (1 - δ n) / 2) := fun ℓ => by
      split_ifs
      · exact d0 n
      · linarith [d1 n]
    refine ⟨⟨fun ℓ => (pos ℓ).le, ?_⟩, pos, ?_⟩
    · have two : ∀ i j : three, i ≠ p → j ≠ p → (if p = p then δ n else (1 - δ n) / 2) +
          ((if i = p then δ n else (1 - δ n) / 2) + (if j = p then δ n else (1 - δ n) / 2)) = 1 := by
        intro i j hi hj
        rw [ite_eq_left rfl, ite_eq_right hi, ite_eq_right hj]
        ring
      rw [CandidateI.Trace.Cover.sum_three]
      rcases three_cases p with rfl | rfl | rfl
      · exact two p3 p5 (by simp) (by simp)
      · exact (add_left_comm _ _ _).trans (two p2 p5 (by simp) (by simp))
      · exact ((add_assoc _ _ _).symm.trans (add_comm _ _)).trans (two p2 p3 (by simp) (by simp))
    · change (if p = p then δ n else (1 - δ n) / 2) < c
      rw [ite_eq_left rfl]
      exact dc n

/-! ### Theorem 6.3 -/

variable {S : Alphabet}

theorem region_sum {b x : S → ℝ} (hx : x ∈ Fam.region S b) : 0 ≤ 1 - ∑ p, b p := by
  have := Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset S)) => hx.2 p
  rw [hx.1.2] at this
  linarith

/-- The region `{x ≥ b}` of the simplex lies in the image of the simplex by `y ↦ b + (1 - ‖b‖₁) y`. -/
theorem region_sub {b x : S → ℝ} (hx : x ∈ Fam.region S b) :
    ∃ y ∈ Fam.simplex S, x = b + (1 - ∑ p, b p) • y := by
  have t0 := region_sum hx
  have total : ∑ p, (x p - b p) = 1 - ∑ p, b p := by rw [Finset.sum_sub_distrib, hx.1.2]
  rcases t0.eq_or_lt with h | h
  · refine ⟨x, hx.1, ?_⟩
    rw [← h] at total
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sub_nonneg.2 (hx.2 p)).1 total
    rw [← h, zero_smul, add_zero]
    exact funext fun p => sub_eq_zero.1 (z p (mem_univ p))
  · refine ⟨(1 - ∑ p, b p)⁻¹ • (x - b), ⟨fun p => ?_, ?_⟩, ?_⟩
    · exact mul_nonneg (inv_nonneg.2 h.le) (sub_nonneg.2 (hx.2 p))
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, total, inv_mul_cancel₀ h.ne']
    · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul, add_sub_cancel]

/-- The two-dimensional measure of the region `{x ≥ b}` is at most `(1 - ‖b‖₁)²` times the one of the triangle. -/
theorem region_area (b : S → ℝ) :
    μH[2] (Fam.region S b) ≤ ENNReal.ofReal ((1 - ∑ p, b p) ^ 2) * μH[2] (Fam.simplex S) := by
  rcases (Fam.region S b).eq_empty_or_nonempty with e | ⟨x, hx⟩
  · rw [e, measure_empty]
    exact zero_le
  have t0 := region_sum hx
  have lip : LipschitzWith (Real.toNNReal (1 - ∑ p, b p))
      fun y : S → ℝ => b + (1 - ∑ p, b p) • y := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg t0, Real.coe_toNNReal _ t0]
  calc μH[2] (Fam.region S b)
      ≤ μH[2] ((fun y : S → ℝ => b + (1 - ∑ p, b p) • y) '' Fam.simplex S) :=
        measure_mono fun x hx => by
          obtain ⟨y, hy, e⟩ := region_sub hx
          exact ⟨y, hy, e.symm⟩
    _ ≤ (Real.toNNReal (1 - ∑ p, b p) : ENNReal) ^ (2 : ℝ) * μH[2] (Fam.simplex S) :=
        lip.hausdorffMeasure_image_le zero_le_two _
    _ = _ := by
        congr 1
        change ENNReal.ofReal (1 - ∑ p, b p) ^ (2 : ℝ) = _
        rw [ENNReal.ofReal_rpow_of_nonneg t0 zero_le_two, Real.rpow_two]

theorem weight_limit : limitingSupport weightList = Fam.simplex three := (weight_limiting three_prime).2

theorem vertex_mem (q : three) : (Pi.single q 1 : three → ℝ) ∈ Fam.simplex three := by
  rw [simplex_eq]
  exact subset_convexHull ℝ _ ⟨q, rfl⟩

/-- No cover satisfies the strict inequality of Theorem 6.3. -/
theorem weight_no_cover : ¬ StrictCover weightList := by
  rintro ⟨ι, _, b, pb, le, strict, cov⟩
  refine absurd strict (not_lt.2 ?_)
  refine CandidateI.Trace.NoCover.no_cover (Λ := Fam.simplex three) ?_ ⟨_, vertex_mem p2⟩
    (fun x hx => hx.2) (fun p => ?_) b pb le fun x hx => cov x ?_
  · rw [simplex_eq]
    exact (convex_convexHull ℝ _).isPreconnected
  · by_cases h : p = p2
    · exact ⟨_, vertex_mem p3, by rw [h]; exact Pi.single_eq_of_ne (by simp) _⟩
    · exact ⟨_, vertex_mem p2, Pi.single_eq_of_ne h _⟩
  · rw [CandidateI.PrincipalNotation.limit_mem, weight_limit]
    exact hx

/-! ### Theorem 9.2 -/

theorem weight_trace (p : ℕ) : trace weightList p =
    trace (column (none : Option Label) fun _ : Unit => geo (axes ![p2, p3, p5])) p := by
  have e : limitingSupport weightList =
      limitingSupport (column (none : Option Label) fun _ : Unit => geo (axes ![p2, p3, p5])) := by
    rw [weight_limit, axes_limiting three_prime, range_three (fun i => (Pi.single i 1 : three → ℝ)),
      simplex_eq]
  unfold trace
  rw [e]

/-- The traces at `2`, `3`, `5` are the edges; at any other prime the trace is the triangle; none is finite. -/
theorem weight_traces :
    trace weightList 2 = segment ℝ (Pi.single p3 1) (Pi.single p5 1) ∧
    trace weightList 3 = segment ℝ (Pi.single p2 1) (Pi.single p5 1) ∧
    trace weightList 5 = segment ℝ (Pi.single p2 1) (Pi.single p3 1) ∧
    (∀ p : ℕ, p ∉ three → trace weightList p = Fam.simplex three) ∧
    ∀ p : ℕ, ¬ (trace weightList p).Finite := by
  have h23 : p2 ≠ p3 := by simp
  have h25 : p2 ≠ p5 := by simp
  have h35 : p3 ≠ p5 := by simp
  have t : ∀ (p : three) (a b : Fin 3), {k : Fin 3 | (![p2, p3, p5] : Fin 3 → three) k ≠ p} = {a, b} →
      trace weightList p = segment ℝ (Pi.single ((![p2, p3, p5] : Fin 3 → three) a) 1)
        (Pi.single ((![p2, p3, p5] : Fin 3 → three) b) 1) := by
    intro p a b h
    rw [weight_trace, axes_trace three_prime, h, Set.image_pair, convexHull_pair]
  have t2 : trace weightList 2 = segment ℝ (Pi.single p3 1) (Pi.single p5 1) :=
    t p2 1 2 (by ext k; fin_cases k <;> simp)
  have t3 : trace weightList 3 = segment ℝ (Pi.single p2 1) (Pi.single p5 1) :=
    t p3 0 2 (by ext k; fin_cases k <;> simp)
  have t5 : trace weightList 5 = segment ℝ (Pi.single p2 1) (Pi.single p3 1) :=
    t p5 0 1 (by ext k; fin_cases k <;> simp)
  have out : ∀ p : ℕ, p ∉ three → trace weightList p = Fam.simplex three := fun p hp => by
    rw [trace_outside weightList hp, weight_limit]
  refine ⟨t2, t3, t5, out, fun p => ?_⟩
  by_cases hp : p ∈ three
  · rcases three_cases ⟨p, hp⟩ with h | h | h <;> obtain rfl := congrArg Subtype.val h
    · exact t2 ▸ edge_infinite h35
    · exact t3 ▸ edge_infinite h25
    · exact t5 ▸ edge_infinite h23
  · rw [out p hp, simplex_eq]
    refine fun fin => edge_infinite h23 (fin.subset ?_)
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨p2, rfl⟩)
      (subset_convexHull ℝ _ ⟨p3, rfl⟩)

/-! ### The support of the denominator (Corollary `twodirections`) -/

theorem denominator_coeff (T : Finset S) :
    (∏ q ∈ T, (1 - X q) : MvPolynomial S K).coeff 0 = 1 ∧ ∀ p : S,
      (∏ q ∈ T, (1 - X q) : MvPolynomial S K).coeff (Finsupp.single p 1) = if p ∈ T then -1 else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun p => ?_⟩
    have ne : ¬ (0 : S →₀ ℕ) = Finsupp.single p 1 := fun h =>
      one_ne_zero (Finsupp.single_eq_zero.1 h.symm)
    rw [Finset.prod_empty, MvPolynomial.coeff_one, ite_eq_right ne, ite_eq_right (Finset.notMem_empty p)]
  | insert a T ha ih =>
    have e : (∏ q ∈ insert a T, (1 - X q) : MvPolynomial S K) =
        ∏ q ∈ T, (1 - X q) - (∏ q ∈ T, (1 - X q)) * X a := by
      rw [Finset.prod_insert ha]
      ring
    refine ⟨?_, fun p => ?_⟩
    · have z : ¬ a ∈ (0 : S →₀ ℕ).support := by simp
      rw [e, coeff_sub, ih.1, coeff_mul_X', ite_eq_right z, sub_zero]
    · rw [e, coeff_sub, ih.2, coeff_mul_X', Finsupp.support_single p one_ne_zero]
      by_cases h : a = p
      · subst h
        rw [ite_eq_right ha, ite_eq_left (Finset.mem_singleton_self a), tsub_self, ih.1,
          ite_eq_left (Finset.mem_insert_self a T), zero_sub]
      · rw [ite_eq_right (fun k => h (Finset.mem_singleton.1 k)), sub_zero]
        have i : p ∈ insert a T ↔ p ∈ T := by
          rw [Finset.mem_insert]
          exact or_iff_right (Ne.symm h)
        by_cases hp : p ∈ T
        · rw [ite_eq_left hp, ite_eq_left (i.2 hp)]
        · rw [ite_eq_right hp, ite_eq_right fun k => hp (i.1 k)]

/-- The support of `∏_{p ∈ S} (1 - X_p)` spans `ℚ^S`. -/
theorem denominator_span : Submodule.span ℚ (Width.vec ''
    ((∏ q : S, (1 - X q) : MvPolynomial S K).support : Set (S →₀ ℕ))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have e : v = ∑ p, v p • (Pi.single p 1 : S → ℚ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨Finsupp.single p 1, ?_, ?_⟩
  · rw [Finset.mem_coe, mem_support_iff, (denominator_coeff univ).2 p, ite_eq_left (mem_univ p)]
    exact neg_ne_zero.2 one_ne_zero
  · funext j
    by_cases h : j = p
    · subst h
      simp [Width.vec]
    · simp [Width.vec, Finsupp.single_eq_of_ne h, Pi.single_eq_of_ne h]

theorem denominator_finrank : Module.finrank ℚ (Submodule.span ℚ (Width.vec ''
    ((∏ q : three, (1 - X q) : MvPolynomial three K).support : Set (three →₀ ℕ)))) = 3 := by
  rw [denominator_span, finrank_top, Module.finrank_fintype_fun_eq_card]
  exact (Fintype.card_coe three).trans (by decide)

/-- `∏_p (1 - X_p)` times the symbol is `∏_p X_p`. -/
theorem weight_symbol_eq : ((∏ q : S, (1 - X q) : MvPolynomial S K) : RowRing S) * weightSymbol S =
    ((∏ q : S, X q : MvPolynomial S K) : RowRing S) := by
  have d : ((∏ q : S, (1 - X q) : MvPolynomial S K) : RowRing S) =
      ∏ q : S, (1 - MvPowerSeries.X q : RowRing S) := by
    change (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S K →+* MvPowerSeries S K) (∏ q : S, (1 - X q)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [map_sub, map_one]
    exact congrArg (1 - ·) (MvPolynomial.coe_X q)
  have n : ((∏ q : S, X q : MvPolynomial S K) : RowRing S) = ∏ q : S, (MvPowerSeries.X q : RowRing S) := by
    change (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial S K →+* MvPowerSeries S K) (∏ q : S, X q) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun q _ => MvPolynomial.coe_X q
  rw [d, n, weightSymbol, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have u : MvPowerSeries.constantCoeff (1 - MvPowerSeries.X q : RowRing S) ≠ 0 := by
    rw [constantCoeff_one_sub_X]
    exact one_ne_zero
  calc (1 - MvPowerSeries.X q : RowRing S) * (MvPowerSeries.X q * (1 - MvPowerSeries.X q)⁻¹)
      = MvPowerSeries.X q * ((1 - MvPowerSeries.X q) * (1 - MvPowerSeries.X q)⁻¹) := by ring
    _ = MvPowerSeries.X q := by rw [MvPowerSeries.mul_inv_cancel _ u, mul_one]

/-! ### The value -/

/-- The coefficients of the function of the symbol: the weight `ν_2 ν_3 ν_5`. -/
theorem weight_coeff (n : ℕ) : PowerSeries.coeff n (action three_prime (weightList ())) =
    if n = 0 then (0 : K) else
      (n.factorization 2 : K) * ((n.factorization 3 : K) * (n.factorization 5 : K)) := by
  have h := weight_symbol three_prime n
  rw [prod_three] at h
  exact h

/-- Theorem B for the weight `ν_2 ν_3 ν_5`: the value at every point of the punctured disc is transcendental. -/
theorem value_transcendental {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    Transcendental K (∑' n, embed (PowerSeries.coeff n (action three_prime (weightList ()))) *
      embed α ^ n) := by
  let e : ℕ →₀ ℕ := Finsupp.single 2 1 + (Finsupp.single 3 1 + Finsupp.single 5 1)
  have val (p : ℕ) : e p = (if 2 = p then 1 else 0) + ((if 3 = p then 1 else 0) + if 5 = p then 1 else 0) := by
    simp only [e, Finsupp.add_apply, Finsupp.single_apply]
  have ne : e ≠ 0 := fun h => by
    have := val 2
    rw [h] at this
    simp at this
  have primes : ∀ p ∈ e.support, Nat.Prime p := by
    intro p hp
    rw [Finsupp.mem_support_iff, val] at hp
    by_cases h2 : 2 = p
    · exact h2 ▸ Nat.prime_two
    by_cases h3 : 3 = p
    · exact h3 ▸ Nat.prime_three
    by_cases h5 : 5 = p
    · exact h5 ▸ Nat.prime_five
    · simp [h2, h3, h5] at hp
  have h := (I6B.all_prime_monomials ⟨nz, lt⟩).transcendental ⟨e, ne, primes⟩
  have eq : I6B.primeValue α ⟨e, ne, primes⟩ =
      ∑' n, embed (PowerSeries.coeff n (action three_prime (weightList ()))) * embed α ^ n := by
    refine tsum_congr fun n => ?_
    rw [weight_coeff]
    by_cases hn : n = 0
    · rw [ite_eq_left hn, ite_eq_left hn, map_zero, zero_mul]
    · rw [ite_eq_right hn, ite_eq_right hn]
      congr 2
      have add : ∀ x y : ℕ →₀ ℕ, ((x + y).prod fun p k => (n.factorization p : K) ^ k) =
          (x.prod fun p k => (n.factorization p : K) ^ k) * y.prod fun p k => (n.factorization p : K) ^ k :=
        fun x y => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
      have one (q : ℕ) : ((Finsupp.single q 1 : ℕ →₀ ℕ).prod fun p k => (n.factorization p : K) ^ k) =
          n.factorization q := by
        rw [Finsupp.prod_single_index]
        · exact pow_one _
        · exact pow_zero _
      change (e.prod fun p k => (n.factorization p : K) ^ k) = _
      rw [add, add, one, one, one]
  rwa [eq] at h

/-! ### The paragraph -/

/-- **Section 17, "A three-prime family"** (label `threeprime`), first paragraph, for the weight `ν_2 ν_3 ν_5`.
(1) The symbol is `∏_p X_p/(1 - X_p)` at `z/(1 - z)`; its function is `∑ ν_2(n) ν_3(n) ν_5(n) z^n`.
(2) The limiting log proportions fill the closed triangle.
(3) For any face and distinguished prime, infinitely many interior directions lie below any prescribed share, and
the support condition of Theorem 2.8 fails.
(4) The region `x ≥ b` has relative area at most `(1 - ‖b‖₁)²`, and there is no strict cover (Theorem 6.3).
(5) At each of `2, 3, 5` the trace is an edge and at every other prime the triangle, so Theorem 9.2 does not apply.
(6) The support of the denominator `∏_p (1 - X_p)` spans three dimensions (`twodirections`).
(7) Theorem B: the value at `2/3` is transcendental.
Uses: none. Difference: the area is the two-dimensional Hausdorff measure; the absence of a strict cover is proved by
connectedness (`Trace.NoCover.no_cover`) and not by the area. -/
theorem three_prime_family :
    -- (1)
    (((∏ q : three, (1 - X q) : MvPolynomial three K) : RowRing three) * weightSymbol three =
        ((∏ q : three, X q : MvPolynomial three K) : RowRing three) ∧
      ∀ n, PowerSeries.coeff n (action three_prime (weightList ())) = if n = 0 then (0 : K) else
        (n.factorization 2 : K) * ((n.factorization 3 : K) * (n.factorization 5 : K))) ∧
    -- (2)
    limitingSupport weightList = Fam.simplex three ∧
    -- (3)
    (∀ p : three, ∀ c : ℝ, 0 < c → {x ∈ Fam.simplex three | (∀ ℓ, 0 < x ℓ) ∧ x p < c}.Infinite) ∧
    (∀ p q : three, p ≠ q → ¬ ∃ (c Γ : ℝ) (k : ℕ) (b : Fin k → ℕ), 0 < c ∧ 1 ≤ Γ ∧ (∀ i, 1 < b i) ∧
      ∀ s ∈ listSupport weightList,
        (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) ∨
        ∃ (i : Fin k) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) ∧
    -- (4)
    (∀ b : three → ℝ, (∀ p, 0 ≤ b p) → μH[2] {x ∈ Fam.simplex three | ∀ p, b p ≤ x p} ≤
      ENNReal.ofReal ((1 - ∑ p, b p) ^ 2) * μH[2] (Fam.simplex three)) ∧
    ¬ StrictCover weightList ∧
    -- (5)
    (trace weightList 2 = segment ℝ (Pi.single p3 1) (Pi.single p5 1) ∧
      trace weightList 3 = segment ℝ (Pi.single p2 1) (Pi.single p5 1) ∧
      trace weightList 5 = segment ℝ (Pi.single p2 1) (Pi.single p3 1) ∧
      (∀ p : ℕ, p ∉ three → trace weightList p = Fam.simplex three) ∧
      ∀ p : ℕ, ¬ (trace weightList p).Finite) ∧
    -- (6)
    Module.finrank ℚ (Submodule.span ℚ (Width.vec ''
      ((∏ q : three, (1 - X q) : MvPolynomial three K).support : Set (three →₀ ℕ)))) = 3 ∧
    -- (7)
    Transcendental K (∑' n, embed (PowerSeries.coeff n (action three_prime (weightList ()))) *
      (2 / 3 : ℂ) ^ n) := by
  refine ⟨⟨weight_symbol_eq, weight_coeff⟩, weight_limit, fun p c hc => interior_infinite p hc, ?_,
    fun b _ => region_area b, weight_no_cover, weight_traces, denominator_finrank, ?_⟩
  · rintro p q pq ⟨c, Γ, k, b, hc, hΓ, hb, cond⟩
    exact weight_not_face pq hc hΓ b hb cond
  · have e : embed (2 / 3 : K) = 2 / 3 := by rw [map_div₀, map_ofNat, map_ofNat]
    have h := value_transcendental (α := 2 / 3) (by norm_num) (by rw [e]; norm_num)
    rwa [e] at h

end
end CandidateI.Sections
