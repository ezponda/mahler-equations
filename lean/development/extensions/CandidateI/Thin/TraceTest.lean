import CandidateI.Thin.FinalStatement

/-!
# Proposition 9.3 (`thintest`) of Article I: recognizing a finite trace

Article I, `papers/I/thin.tex`, Proposition `thintest` and its proof (Section "Proof of
Proposition `thintest`"). The definitions are those of the statement of Theorem 9.2
(`CandidateI.Thin.Final.trace`, `limitingSupport`, `listSupport`, and `CandidateI.Thin.Fam.xvec`
for `x(s)`).

* `trace_sub` ((iii) ⇒ (i) of (b), with the localization of the trace): if finitely many nonzero
  `v_1, …, v_h ∈ ℕ^S` with vanishing `p`-entry and `C ≥ 1` are such that every supported exponent
  `a = a_p e_p + a'` satisfies `|a'| ≤ C (1 + a_p)` or `a' = j v_i + w` with `|w| ≤ C (1 + a_p)`,
  then the trace at `p` is contained in `{x(s(v_1)), …, x(s(v_h))}`; `trace_finite`: it is finite.

The proof is a direct estimate instead of the passage to the directions `ȧ'` of the printed proof:
for a supported `a` with `Λ = log s(a)`, either `1 ≤ K (x(s(a))_p + 1/Λ)` (first alternative) or
`‖x(s(a)) − x(s(v_i))‖_∞ ≤ K (x(s(a))_p + 1/Λ)` (second alternative), with `K` depending on `C`,
`S` and `p` only (`alternative`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset Filter Topology
open scoped Classical

namespace CandidateI.Thin.TraceTest
noncomputable section

open CandidateI.Thin.Final CandidateI.Thin.Fam

variable {S : Alphabet}

/-! ### Exponent vectors -/

/-- `|b|`, the sum of the entries of `b ∈ ℕ^S`. -/
def size (b : S →₀ ℕ) : ℕ := ∑ ℓ : S, b ℓ

/-- `log s(b) = Σ_ℓ b_ℓ log ℓ`. -/
def Lg (b : S →₀ ℕ) : ℝ := ∑ ℓ : S, (b ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)

/-- `Σ_{ℓ ∈ S} log ℓ`. -/
def Lsum (S : Alphabet) : ℝ := ∑ ℓ : S, Real.log ((ℓ : ℕ) : ℝ)

/-- The constant `K = 1 + C Σ log ℓ / log p + C Σ log ℓ`. -/
def Kc (S : Alphabet) (pS : S) (C : ℝ) : ℝ :=
  1 + C * Lsum S / Real.log ((pS : ℕ) : ℝ) + C * Lsum S

theorem log_nonneg' (ℓ : S) : 0 ≤ Real.log ((ℓ : ℕ) : ℝ) := Real.log_natCast_nonneg _

theorem Lsum_nonneg : 0 ≤ Lsum S := sum_nonneg fun ℓ _ => log_nonneg' ℓ

theorem Lg_add (b c : S →₀ ℕ) : Lg (b + c) = Lg b + Lg c := by
  simp only [Lg, Finsupp.add_apply, Nat.cast_add, add_mul, sum_add_distrib]

theorem Lg_smul (m : ℕ) (b : S →₀ ℕ) : Lg (m • b) = m * Lg b := by
  simp only [Lg, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, mul_sum, mul_assoc]

theorem Lg_single (pS : S) (n : ℕ) : Lg (Finsupp.single pS n) = n * Real.log ((pS : ℕ) : ℝ) := by
  simp only [Lg, Finsupp.single_apply]
  rw [Finset.sum_eq_single pS]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem term_le_Lg (b : S →₀ ℕ) (ℓ : S) : (b ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) ≤ Lg b :=
  single_le_sum (f := fun ℓ => (b ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ))
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg' ℓ)) (mem_univ ℓ)

theorem Lg_nonneg (b : S →₀ ℕ) : 0 ≤ Lg b :=
  sum_nonneg fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg' ℓ)

theorem Lg_le (b : S →₀ ℕ) : Lg b ≤ size b * Lsum S := by
  unfold Lg size
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact single_le_sum (f := fun ℓ : S => Real.log ((ℓ : ℕ) : ℝ)) (fun ℓ _ => log_nonneg' ℓ)
    (mem_univ ℓ)

theorem Lg_pos (hs : PrimeSet S) {b : S →₀ ℕ} (hb : b ≠ 0) : 0 < Lg b := by
  obtain ⟨ℓ, hℓ⟩ := Finsupp.ne_iff.mp hb
  have h1 : (0 : ℝ) < b ℓ := by
    have : b ℓ ≠ 0 := by simpa using hℓ
    exact_mod_cast Nat.pos_of_ne_zero this
  exact (mul_pos h1 (prime_pos (fun ℓ h => hs ℓ h) ℓ)).trans_le (term_le_Lg b ℓ)

theorem factorization_dil (hs : PrimeSet S) (a : S →₀ ℕ) (ℓ : S) :
    (dil S a).factorization (ℓ : ℕ) = a ℓ := by
  rw [dil_factorization S (fun ℓ h => hs ℓ h)]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective a ℓ

theorem log_dil (hs : PrimeSet S) (a : S →₀ ℕ) : Real.log (dil S a : ℝ) = Lg a := by
  rw [log_eq_sum S (fun ℓ h => hs ℓ h) (dil_ne_zero S (fun ℓ h => hs ℓ h) a)
    (dil_smooth S (fun ℓ h => hs ℓ h) a)]
  unfold Lg
  exact sum_congr rfl fun ℓ _ => by rw [factorization_dil hs a ℓ]

theorem xvec_dil (hs : PrimeSet S) (a : S →₀ ℕ) (ℓ : S) :
    xvec S (dil S a) ℓ = (a ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) / Lg a := by
  unfold xvec
  rw [factorization_dil hs a ℓ, log_dil hs a]

/-! ### The estimate -/

/-- The numerical core of the second alternative. -/
theorem bound_aux {P Lw m lam Λ σ α β : ℝ} (hP : 0 ≤ P) (hLw : 0 ≤ Lw) (hlam : 0 < lam)
    (hΛ : Λ = P + m * lam + Lw) (hΛpos : 0 < Λ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ P) (hα0 : 0 ≤ α)
    (hα : α ≤ lam) (hβ0 : 0 ≤ β) (hβ : β ≤ Lw) :
    |(σ + m * α + β) / Λ - α / lam| ≤ (P + Lw) / Λ := by
  rw [div_sub_div _ _ hΛpos.ne' hlam.ne']
  have e : (σ + m * α + β) * lam - Λ * α = (σ + β) * lam - α * (P + Lw) := by
    rw [hΛ]
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hΛpos hlam)]
  have hN : |(σ + β) * lam - α * (P + Lw)| ≤ (P + Lw) * lam := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hα (by linarith : (0 : ℝ) ≤ P + Lw),
        mul_nonneg (add_nonneg hσ0 hβ0) hlam.le]
    · nlinarith [mul_le_mul_of_nonneg_right (add_le_add hσ hβ) hlam.le,
        mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ P + Lw)]
  calc |(σ + β) * lam - α * (P + Lw)| / (Λ * lam) ≤ (P + Lw) * lam / (Λ * lam) :=
        div_le_div_of_nonneg_right hN (mul_pos hΛpos hlam).le
    _ = (P + Lw) / Λ := mul_div_mul_right _ _ hlam.ne'

/-- `a_p log p + Q ≤ K (a_p log p + 1)` when `Q ≤ C (1 + a_p) Σ log ℓ`. -/
theorem num_le (hs : PrimeSet S) (pS : S) {C : ℝ} (hC : 0 ≤ C) {ap Q : ℝ} (hap : 0 ≤ ap)
    (hQ : Q ≤ C * (1 + ap) * Lsum S) :
    ap * Real.log ((pS : ℕ) : ℝ) + Q ≤ Kc S pS C * (ap * Real.log ((pS : ℕ) : ℝ) + 1) := by
  have lp := prime_pos (fun ℓ h => hs ℓ h) pS
  have L0 := Lsum_nonneg (S := S)
  set l := Real.log ((pS : ℕ) : ℝ)
  have e : C * Lsum S / l * (ap * l) = C * Lsum S * ap := by
    field_simp
  have ex : Kc S pS C * (ap * l + 1) = (ap * l + 1) + C * Lsum S / l * (ap * l) +
      C * Lsum S / l + C * Lsum S * (ap * l + 1) := by
    unfold Kc
    ring
  rw [ex, e]
  have h1 : 0 ≤ C * Lsum S / l := by positivity
  have h2 : 0 ≤ C * Lsum S * (ap * l) := by positivity
  nlinarith

theorem Kc_pos (hs : PrimeSet S) (pS : S) {C : ℝ} (hC : 0 ≤ C) : 0 < Kc S pS C := by
  have lp := prime_pos (fun ℓ h => hs ℓ h) pS
  have L0 := Lsum_nonneg (S := S)
  unfold Kc
  have : 0 ≤ C * Lsum S / Real.log ((pS : ℕ) : ℝ) := by positivity
  have : 0 ≤ C * Lsum S := by positivity
  linarith

/-- **The estimate.** For a supported exponent `a` with `Λ = log s(a) > 0` satisfying one of the
two alternatives of (iii): either `1 ≤ K (a_p log p + 1)/Λ` or
`‖x(s(a)) − x(s(v_k))‖_∞ ≤ K (a_p log p + 1)/Λ` for some `k`. -/
theorem alternative (hs : PrimeSet S) (pS : S) {C : ℝ} (hC : 0 ≤ C) {ι : Type}
    (v : ι → S →₀ ℕ) (hv0 : ∀ k, v k ≠ 0) (hvp : ∀ k, v k pS = 0) (a : S →₀ ℕ)
    (hΛ : 0 < Lg a)
    (alt : (size (a.erase pS) : ℝ) ≤ C * (1 + a pS) ∨
      ∃ (k : ι) (m : ℕ) (w : S →₀ ℕ), a.erase pS = m • v k + w ∧
        (size w : ℝ) ≤ C * (1 + a pS)) :
    1 ≤ Kc S pS C * (((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + 1) / Lg a) ∨
      ∃ k, dist (xvec S (dil S a)) (xvec S (dil S (v k))) ≤
        Kc S pS C * (((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + 1) / Lg a) := by
  have L0 := Lsum_nonneg (S := S)
  have dec : a = Finsupp.single pS (a pS) + a.erase pS := (Finsupp.single_add_erase pS a).symm
  have hLa : Lg a = (a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + Lg (a.erase pS) := by
    conv_lhs => rw [dec]
    rw [Lg_add, Lg_single]
  have ap0 : (0 : ℝ) ≤ a pS := Nat.cast_nonneg _
  rcases alt with h1 | ⟨k, m, w, hw, hsz⟩
  · left
    have q : Lg (a.erase pS) ≤ C * (1 + a pS) * Lsum S :=
      (Lg_le _).trans (mul_le_mul_of_nonneg_right h1 L0)
    have n := num_le hs pS hC ap0 q
    rw [← hLa] at n
    rw [← mul_div_assoc, one_le_div hΛ]
    exact n
  · right
    refine ⟨k, ?_⟩
    have lam := Lg_pos hs (hv0 k)
    have hLw := Lg_nonneg w
    have hΛeq : Lg a = (a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + m * Lg (v k) + Lg w := by
      rw [hLa, hw, Lg_add, Lg_smul]
      ring
    have q : Lg w ≤ C * (1 + a pS) * Lsum S :=
      (Lg_le _).trans (mul_le_mul_of_nonneg_right hsz L0)
    have n := num_le hs pS hC ap0 q
    have hr : 0 ≤ ((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + Lg w) / Lg a :=
      div_nonneg (by have := log_nonneg' pS; positivity) hΛ.le
    have bnd : ((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + Lg w) / Lg a ≤
        Kc S pS C * (((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + 1) / Lg a) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right n hΛ.le
    refine le_trans ?_ bnd
    refine (dist_pi_le_iff hr).mpr fun ℓ => ?_
    rw [Real.dist_eq, xvec_dil hs, xvec_dil hs]
    have coord : (a ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) =
        (Finsupp.single pS (a pS) ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) +
          m * ((v k ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) + (w ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) := by
      have := congrArg (fun b : S →₀ ℕ => (b ℓ : ℝ)) dec
      simp only [hw, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_mul] at this
      rw [this]
      ring
    rw [coord]
    have lℓ := log_nonneg' ℓ
    refine bound_aux (by have := log_nonneg' pS; positivity) hLw lam hΛeq hΛ
      (by positivity) ?_ (by positivity) (term_le_Lg _ ℓ) (by positivity) (term_le_Lg _ ℓ)
    by_cases e : ℓ = pS
    · subst e
      simp
    · simp only [Finsupp.single_apply, Ne.symm e, ite_false, Nat.cast_zero, zero_mul]
      have := log_nonneg' pS
      positivity

/-! ### Proposition `thintest`, (iii) ⇒ (i) -/

/-- **Proposition 9.3 (`thintest`), (b) (iii) ⇒ (i), with the location of the trace.** Let the
list `A` have regular entries, `p ∈ S`, nonzero `v_1, …, v_h ∈ ℕ^S` with vanishing `p`-entry and
`C ≥ 1`, such that every supported exponent `a` (`[X^a] B_{i,Θ} ≠ 0`), written
`a = a_p e_p + a'` (`a' = a.erase p`), satisfies `|a'| ≤ C (1 + a_p)` or `a' = j v_k + w` with
`j ∈ ℕ` and `|w| ≤ C (1 + a_p)`. Then the trace at `p` is contained in
`{x(s(v_1)), …, x(s(v_h))}`. The regularity of the entries is not used. -/
theorem trace_sub (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    (_reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p ∈ S) {ι : Type} [Finite ι]
    (v : ι → S →₀ ℕ) (hv0 : ∀ k, v k ≠ 0) (hvp : ∀ k, v k ⟨p, hp⟩ = 0) {C : ℝ} (hC : 1 ≤ C)
    (cond : ∀ (i : I) (j : L) (a : S →₀ ℕ), MvPowerSeries.coeff a (A i j) ≠ 0 →
      (size (a.erase ⟨p, hp⟩) : ℝ) ≤ C * (1 + a ⟨p, hp⟩) ∨
      ∃ (k : ι) (m : ℕ) (w : S →₀ ℕ), a.erase ⟨p, hp⟩ = m • v k + w ∧
        (size w : ℝ) ≤ C * (1 + a ⟨p, hp⟩)) :
    trace A p ⊆ Set.range fun k => xvec S (index S (v k)) := by
  set pS : S := ⟨p, hp⟩
  rintro y ⟨hyL, hy0⟩
  rw [limitingSupport_eq] at hyL
  have yp : y pS = 0 := hy0 hp
  by_contra hne
  have hcl : IsClosed (Set.range fun k => xvec S (index S (v k))) := (Set.finite_range _).isClosed
  obtain ⟨ε, εpos, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hne)
  have C0 : 0 ≤ C := by linarith
  have Kpos := Kc_pos hs pS C0
  set K := Kc S pS C
  set η := min (1 / (2 * K)) (ε / (2 * K + 1)) with hη
  have ηpos : 0 < η := lt_min (by positivity) (by positivity)
  have freq := (mapClusterPt_iff_frequently.mp hyL) (Metric.ball y η) (Metric.ball_mem_nhds y ηpos)
  have ev : ∀ᶠ s in atTop ⊓ 𝓟 (listSupport A), s ∈ listSupport A ∧ 1 / η < Real.log (s : ℝ) :=
    Filter.eventually_inf_principal.mpr
      (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        (1 / η)).mono fun s hs' hsT => ⟨hsT, hs'⟩)
  obtain ⟨s, hsb, hsT, hlog⟩ := (freq.and_eventually ev).exists
  obtain ⟨i, j, a, ha, rfl⟩ := hsT
  rw [← dil_eq_index] at hsb hlog
  rw [log_dil hs] at hlog
  have Λpos : 0 < Lg a := (by positivity : (0 : ℝ) < 1 / η).trans hlog
  have hX : (a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) / Lg a < η := by
    have d1 := dist_le_pi_dist (xvec S (dil S a)) y pS
    rw [Real.dist_eq, yp, sub_zero, xvec_dil hs] at d1
    exact (le_abs_self _).trans_lt (d1.trans_lt hsb)
  have hinv : 1 / Lg a < η := (one_div_lt Λpos ηpos).mpr hlog
  have hsum : ((a pS : ℝ) * Real.log ((pS : ℕ) : ℝ) + 1) / Lg a < 2 * η := by
    rw [add_div]
    linarith
  have hKη : K * (2 * η) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (2 * K)) (ε / (2 * K + 1)))
      (by positivity : (0 : ℝ) ≤ 2 * K)
    rw [← hη] at this
    calc K * (2 * η) = 2 * K * η := by ring
      _ ≤ 2 * K * (1 / (2 * K)) := this
      _ = 1 := by field_simp
  have hεη : (2 * K + 1) * η ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / (2 * K)) (ε / (2 * K + 1)))
      (by positivity : (0 : ℝ) ≤ 2 * K + 1)
    rw [← hη] at this
    calc (2 * K + 1) * η ≤ (2 * K + 1) * (ε / (2 * K + 1)) := this
      _ = ε := by field_simp
  rcases alternative hs pS C0 v hv0 hvp a Λpos (cond i j a ha) with h1 | ⟨k, hk⟩
  · have := mul_lt_mul_of_pos_left hsum Kpos
    linarith
  · have hk' := hk.trans_lt (mul_lt_mul_of_pos_left hsum Kpos)
    have hd : dist (xvec S (dil S (v k))) y < ε := by
      calc dist (xvec S (dil S (v k))) y ≤
            dist (xvec S (dil S (v k))) (xvec S (dil S a)) + dist (xvec S (dil S a)) y :=
            dist_triangle _ _ _
        _ < K * (2 * η) + η := by
            rw [dist_comm]
            exact add_lt_add hk' hsb
        _ = (2 * K + 1) * η := by ring
        _ ≤ ε := hεη
    exact hball hd ⟨k, by rw [dil_eq_index]⟩

/-- **(iii) ⇒ (i)**: under the hypotheses of `trace_sub` the trace at `p` is finite. -/
theorem trace_finite (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p ∈ S) {ι : Type} [Finite ι]
    (v : ι → S →₀ ℕ) (hv0 : ∀ k, v k ≠ 0) (hvp : ∀ k, v k ⟨p, hp⟩ = 0) {C : ℝ} (hC : 1 ≤ C)
    (cond : ∀ (i : I) (j : L) (a : S →₀ ℕ), MvPowerSeries.coeff a (A i j) ≠ 0 →
      (size (a.erase ⟨p, hp⟩) : ℝ) ≤ C * (1 + a ⟨p, hp⟩) ∨
      ∃ (k : ι) (m : ℕ) (w : S →₀ ℕ), a.erase ⟨p, hp⟩ = m • v k + w ∧
        (size w : ℝ) ≤ C * (1 + a ⟨p, hp⟩)) :
    (trace A p).Finite :=
  (Set.finite_range _).subset (trace_sub hs A reg hp v hv0 hvp hC cond)

/-- The printed form with `v_1, …, v_h`. -/
theorem trace_finite_fin (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p ∈ S) {h : ℕ}
    (v : Fin h → S →₀ ℕ) (hv0 : ∀ k, v k ≠ 0) (hvp : ∀ k, v k ⟨p, hp⟩ = 0) {C : ℝ} (hC : 1 ≤ C)
    (cond : ∀ (i : I) (j : L) (a : S →₀ ℕ), MvPowerSeries.coeff a (A i j) ≠ 0 →
      (size (a.erase ⟨p, hp⟩) : ℝ) ≤ C * (1 + a ⟨p, hp⟩) ∨
      ∃ (k : Fin h) (m : ℕ) (w : S →₀ ℕ), a.erase ⟨p, hp⟩ = m • v k + w ∧
        (size w : ℝ) ≤ C * (1 + a ⟨p, hp⟩)) :
    trace A p ⊆ Set.range (fun k => xvec S (index S (v k))) ∧ (trace A p).Finite :=
  ⟨trace_sub hs A reg hp v hv0 hvp hC cond, trace_finite hs A reg hp v hv0 hvp hC cond⟩

/-! ### The sufficient condition: denominators that are polynomials in one monomial on `X_p = 0` -/

theorem size_add (b c : S →₀ ℕ) : size (b + c) = size b + size c := by
  simp only [size, Finsupp.add_apply, sum_add_distrib]

theorem size_erase_le (b : S →₀ ℕ) (pS : S) : size (b.erase pS) ≤ size b :=
  sum_le_sum fun ℓ _ => by
    rw [Finsupp.erase_apply]
    split_ifs <;> omega

theorem size_pos {e : S →₀ ℕ} (he : e ≠ 0) : 0 < size e := by
  obtain ⟨ℓ, hℓ⟩ := Finsupp.ne_iff.mp he
  have : 0 < e ℓ := Nat.pos_of_ne_zero (by simpa using hℓ)
  exact this.trans_le (single_le_sum (f := fun ℓ => e ℓ) (fun _ _ => Nat.zero_le _) (mem_univ ℓ))

theorem size_le_totalDegree {P : MvPolynomial S K} {e : S →₀ ℕ} (he : P.coeff e ≠ 0) :
    size e ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree (mem_support_iff.mpr he)
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-- The monomials of `g(X^v)` are powers of `X^v`. -/
theorem mono_support {v e : S →₀ ℕ} (g : Polynomial K)
    (h : (Polynomial.aeval (monomial v (1 : K)) g).coeff e ≠ 0) : ∃ j : ℕ, e = j • v := by
  by_contra hne
  apply h
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
  split_ifs with h'
  · exact absurd ⟨i, h'.symm⟩ hne
  · exact smul_zero _

/-- The decomposition of (iii) for one exponent: `a' = m v + w` with `|w| ≤ C₀ (1 + a_p)`. -/
def Good (pS : S) (v : S →₀ ℕ) (C₀ : ℕ) (a : S →₀ ℕ) : Prop :=
  ∃ (m : ℕ) (w : S →₀ ℕ), a.erase pS = m • v + w ∧ size w ≤ C₀ * (1 + a pS)

/-- **One entry.** If `Q B = N` with `Q(0) = 1` and every monomial of `Q` without `X_p` is a power
of `X^v`, then every supported exponent of `B` decomposes as in (iii) with
`C₀ = max(deg N, deg Q)` (induction on `|a|`, through `B_a = N_a − Σ_{e ≠ 0} Q_e B_{a−e}`). -/
theorem good_of_denominator (pS : S) {B : RowRing S} {N Q : MvPolynomial S K}
    (one : constantCoeff Q = 1) (eq : (Q : RowRing S) * B = N) (v : S →₀ ℕ)
    (hQ : ∀ e, Q.coeff e ≠ 0 → e pS = 0 → ∃ j : ℕ, e = j • v) :
    ∀ a, MvPowerSeries.coeff a B ≠ 0 → Good pS v (max N.totalDegree Q.totalDegree) a := by
  set C₀ := max N.totalDegree Q.totalDegree
  suffices H : ∀ n, ∀ a, size a = n → MvPowerSeries.coeff a B ≠ 0 → Good pS v C₀ a from
    fun a ha => H _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hsz ha
  have key : MvPowerSeries.coeff a ((Q : RowRing S) * B) = N.coeff a := by
    rw [eq, MvPolynomial.coeff_coe]
  rw [MvPowerSeries.coeff_mul] at key
  by_cases hex : ∃ x ∈ antidiagonal a, x ≠ (0, a) ∧
      MvPowerSeries.coeff x.1 (Q : RowRing S) * MvPowerSeries.coeff x.2 B ≠ 0
  · obtain ⟨⟨e, b⟩, hx, hne, hprod⟩ := hex
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    change e + b = a at hx
    have hQe : Q.coeff e ≠ 0 := by
      rw [← MvPolynomial.coeff_coe]
      exact left_ne_zero_of_mul hprod
    have hBb : MvPowerSeries.coeff b B ≠ 0 := right_ne_zero_of_mul hprod
    have e0 : e ≠ 0 := by
      rintro rfl
      apply hne
      rw [zero_add] at hx
      rw [hx]
    have hlt : size b < n := by
      rw [← hsz, ← hx, size_add]
      have := size_pos e0
      omega
    obtain ⟨m, w, hw, hws⟩ := ih (size b) hlt b rfl hBb
    have he : size e ≤ C₀ := (size_le_totalDegree hQe).trans (le_max_right _ _)
    have hap : a pS = e pS + b pS := by rw [← hx, Finsupp.add_apply]
    by_cases hep : e pS = 0
    · obtain ⟨j, hj⟩ := hQ e hQe hep
      have ee : e.erase pS = e := by
        ext ℓ
        rw [Finsupp.erase_apply]
        split_ifs with h
        · rw [h, hep]
        · rfl
      refine ⟨j + m, w, ?_, ?_⟩
      · rw [← hx, Finsupp.erase_add, hw, ee, hj, add_smul]
        abel
      · rw [hap, hep, zero_add]
        exact hws
    · refine ⟨m, w + e.erase pS, ?_, ?_⟩
      · rw [← hx, Finsupp.erase_add, hw]
        abel
      · rw [size_add]
        have h1 : size (e.erase pS) ≤ C₀ := (size_erase_le e pS).trans he
        have h2 : 1 + b pS + 1 ≤ 1 + a pS := by omega
        calc size w + size (e.erase pS) ≤ C₀ * (1 + b pS) + C₀ := add_le_add hws h1
          _ = C₀ * (1 + b pS + 1) := by ring
          _ ≤ C₀ * (1 + a pS) := Nat.mul_le_mul_left _ h2
  · simp only [not_exists, not_and, not_not] at hex
    have hs : ∑ x ∈ antidiagonal a, MvPowerSeries.coeff x.1 (Q : RowRing S) *
        MvPowerSeries.coeff x.2 B =
        MvPowerSeries.coeff (0, a).1 (Q : RowRing S) * MvPowerSeries.coeff (0, a).2 B :=
      Finset.sum_eq_single (0, a) (fun x hx hne => hex x hx hne)
        (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h)
    rw [hs, MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, one,
      one_mul] at key
    have hN : N.coeff a ≠ 0 := key ▸ ha
    have hsa : size a ≤ C₀ := (size_le_totalDegree hN).trans (le_max_left _ _)
    refine ⟨0, a.erase pS, by rw [zero_smul, zero_add], ?_⟩
    calc size (a.erase pS) ≤ size a := size_erase_le a pS
      _ ≤ C₀ := hsa
      _ ≤ C₀ * (1 + a pS) := Nat.le_mul_of_pos_right _ (by omega)

/-- **The sufficient condition after Proposition 9.3.** For every entry `B_{i,Θ}` of the list
let `Q` with `Q(0) = 1` and `Q B_{i,Θ} = N` polynomial be a denominator (for instance the reduced
one), whose restriction to `X_p = 0` is a polynomial `g(X^v)` in a single monomial `X^v` of the
variables `X_ℓ`, `ℓ ≠ p` (the monomial may depend on the entry); the restriction is stated
coefficientwise: the coefficients of `Q` at exponents with vanishing `p`-entry are those of
`g(X^v)`. Then the trace at `p` is finite, and it is contained in the set of the `x(s(v))` for
the nonzero `v` of the entries. -/
theorem trace_finite_of_monomial (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    (den : ∀ i j, ∃ (N Q : MvPolynomial S K), constantCoeff Q = 1 ∧
      (Q : RowRing S) * A i j = N ∧ ∃ (v : S →₀ ℕ) (g : Polynomial K), v ⟨p, hp⟩ = 0 ∧
        ∀ e : S →₀ ℕ, e ⟨p, hp⟩ = 0 → Q.coeff e = (Polynomial.aeval (monomial v (1 : K)) g).coeff e) :
    (trace A p).Finite := by
  set pS : S := ⟨p, hp⟩
  choose N Q one eq v g hvp hres using den
  have reg : ∀ i j, RegularOperator S (A i j) := fun i j => ⟨N i j, Q i j, one i j, eq i j⟩
  let ι := {x : I × L // v x.1 x.2 ≠ 0}
  let C₀ : I × L → ℕ := fun x => max (N x.1 x.2).totalDegree (Q x.1 x.2).totalDegree
  let C : ℝ := 1 + ∑ x : I × L, (C₀ x : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hC₀ : ∀ x, (C₀ x : ℝ) ≤ C := fun x =>
    (single_le_sum (f := fun x => (C₀ x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ x)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine trace_finite hs A reg hp (ι := ι) (fun k => v k.val.1 k.val.2) (fun k => k.property)
    (fun k => hvp _ _) hC fun i j a ha => ?_
  have hQ : ∀ e, (Q i j).coeff e ≠ 0 → e pS = 0 → ∃ n : ℕ, e = n • v i j := fun e he hep =>
    mono_support (g i j) (by rw [← hres i j e hep]; exact he)
  obtain ⟨m, w, hw, hws⟩ := good_of_denominator pS (one i j) (eq i j) (v i j) hQ a ha
  have hb : (size w : ℝ) ≤ C * (1 + a pS) := by
    have h1 : (size w : ℝ) ≤ (C₀ (i, j) : ℝ) * (1 + a pS) := by exact_mod_cast hws
    exact h1.trans (mul_le_mul_of_nonneg_right (hC₀ (i, j)) (by positivity))
  by_cases hv : v i j = 0
  · left
    rw [hw, hv, smul_zero, zero_add]
    exact hb
  · right
    exact ⟨⟨(i, j), hv⟩, m, w, hw, hb⟩

/-- The restriction of a polynomial to `X_p = 0`. -/
def restrictP (pS : S) (Q : MvPolynomial S K) : MvPolynomial S K :=
  MvPolynomial.aeval (fun ℓ => if ℓ = pS then (0 : MvPolynomial S K) else X ℓ) Q

/-- The coefficients of the restriction: those of `Q` at exponents with vanishing `p`-entry. -/
theorem coeff_restrictP (pS : S) (Q : MvPolynomial S K) (e : S →₀ ℕ) :
    (restrictP pS Q).coeff e = if e pS = 0 then Q.coeff e else 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    unfold restrictP
    rw [MvPolynomial.aeval_monomial]
    by_cases hm : m pS = 0
    · have hprod : (m.prod fun i k => (if i = pS then (0 : MvPolynomial S K) else X i) ^ k) =
          monomial m 1 := by
        rw [MvPolynomial.monomial_eq, C_1, one_mul]
        refine Finsupp.prod_congr fun i hi => ?_
        have : ¬ i = pS := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ hm)
        simp [this]
      rw [hprod, algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial]
      split_ifs <;> simp_all
    · have hprod : (m.prod fun i k => (if i = pS then (0 : MvPolynomial S K) else X i) ^ k) =
          0 := Finset.prod_eq_zero (i := pS) (Finsupp.mem_support_iff.mpr hm) (by simp [hm])
      rw [hprod, mul_zero, coeff_monomial]
      split_ifs <;> simp_all
  | add p q hp hq =>
    have e1 : restrictP pS (p + q) = restrictP pS p + restrictP pS q := map_add _ _ _
    have a1 : (restrictP pS p + restrictP pS q).coeff e =
        (restrictP pS p).coeff e + (restrictP pS q).coeff e := by simp
    have a2 : (p + q).coeff e = p.coeff e + q.coeff e := by simp
    rw [e1, a1, a2, hp, hq]
    split_ifs <;> simp

/-- **The sufficient condition, printed form.** For every entry, a denominator `Q` (`Q(0) = 1`,
`Q B_{i,Θ}` polynomial; for instance the reduced denominator) whose restriction to `X_p = 0` is
`g(X^v)` for a polynomial `g` in one variable and a monomial `X^v` in the variables `X_ℓ`,
`ℓ ≠ p` (depending on the entry). Then the trace at `p` is finite. -/
theorem trace_finite_of_restriction (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    (den : ∀ i j, ∃ (N Q : MvPolynomial S K), constantCoeff Q = 1 ∧
      (Q : RowRing S) * A i j = N ∧ ∃ (v : S →₀ ℕ) (g : Polynomial K), v ⟨p, hp⟩ = 0 ∧
        restrictP ⟨p, hp⟩ Q = Polynomial.aeval (monomial v (1 : K)) g) :
    (trace A p).Finite := by
  refine trace_finite_of_monomial hs A hp fun i j => ?_
  obtain ⟨N, Q, one, eq, v, g, hv, hres⟩ := den i j
  refine ⟨N, Q, one, eq, v, g, hv, fun e he => ?_⟩
  rw [← hres, coeff_restrictP]
  simp [he]

/-! ### (i) ⇒ (ii) and lists supported on rays -/

/-- **(i) ⇒ (ii)**: a finite trace is totally disconnected. -/
theorem trace_totallyDisconnected {L : Labels} {I : Type} (A : I → L → RowRing S) (p : ℕ)
    (h : (trace A p).Finite) : IsTotallyDisconnected (trace A p) :=
  h.countable.isTotallyDisconnected

/-- `x(s(j v)) = x(s(v))` for `j ≥ 1`. -/
theorem xvec_smul (hs : PrimeSet S) (v : S →₀ ℕ) {j : ℕ} (hj : j ≠ 0) :
    xvec S (dil S (j • v)) = xvec S (dil S v) := by
  funext ℓ
  rw [xvec_dil hs, xvec_dil hs, Lg_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
  have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  by_cases hL : Lg v = 0
  · rw [hL, mul_zero, div_zero, div_zero]
  · field_simp

/-- **Lists supported on rays** (the case of the example after Proposition 9.3): if every
supported exponent is `j v_k` for nonzero `v_k` with vanishing `p`-entry (or `0`), the trace at
`p` is contained in `{x(s(v_k))}`; and `x(s(v_k))` belongs to the trace as soon as infinitely
many multiples of `v_k` are supported. -/
theorem trace_rays (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p ∈ S) {ι : Type} [Finite ι]
    (v : ι → S →₀ ℕ) (hv0 : ∀ k, v k ≠ 0) (hvp : ∀ k, v k ⟨p, hp⟩ = 0)
    (rays : ∀ (i : I) (j : L) (a : S →₀ ℕ), MvPowerSeries.coeff a (A i j) ≠ 0 →
      a = 0 ∨ ∃ (k : ι) (m : ℕ), a = m • v k) :
    trace A p ⊆ Set.range fun k => xvec S (index S (v k)) := by
  refine trace_sub hs A reg hp v hv0 hvp le_rfl fun i j a ha => ?_
  rcases rays i j a ha with rfl | ⟨k, m, rfl⟩
  · left
    simp [size]
  · right
    refine ⟨k, m, 0, ?_, by simp [size]; positivity⟩
    rw [add_zero]
    ext ℓ
    rw [Finsupp.erase_apply]
    split_ifs with h
    · rw [h, Finsupp.smul_apply, hvp k, smul_zero]
    · rfl

/-- A ray with infinitely many supported multiples gives a point of the trace. -/
theorem mem_trace_of_ray (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {p : ℕ} (hp : p ∈ S) (v : S →₀ ℕ) (hv0 : v ≠ 0) (hvp : v ⟨p, hp⟩ = 0)
    (inf : {m : ℕ | ∃ (i : I) (j : L), MvPowerSeries.coeff (m • v) (A i j) ≠ 0}.Infinite) :
    xvec S (index S v) ∈ trace A p := by
  refine ⟨?_, fun _ => ?_⟩
  · rw [limitingSupport_eq]
    refine mapClusterPt_iff_frequently.mpr fun U hU => ?_
    obtain ⟨ℓ, hℓ⟩ := Finsupp.ne_iff.mp hv0
    have hvℓ : v ℓ ≠ 0 := by simpa using hℓ
    have hinj : Set.InjOn (fun m : ℕ => dil S (m • v))
        ({m : ℕ | ∃ (i : I) (j : L), MvPowerSeries.coeff (m • v) (A i j) ≠ 0} \ {0}) := by
      intro m₁ _ m₂ _ h
      have h1 := congrArg (fun b : S →₀ ℕ => b ℓ) (dil_injective S (fun ℓ h => hs ℓ h) h)
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hvℓ) h1
    have hinf : {s : ℕ | s ∈ listSupport A ∧ xvec S s = xvec S (index S v)}.Infinite := by
      refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr
        (inf.sdiff (Set.finite_singleton 0)))
      rintro _ ⟨m, ⟨⟨i, j, hc⟩, hm0⟩, rfl⟩
      have hm0' : m ≠ 0 := hm0
      refine ⟨⟨i, j, m • v, hc, dil_eq_index _⟩, ?_⟩
      show xvec S (dil S (m • v)) = xvec S (index S v)
      rw [xvec_smul hs v hm0', dil_eq_index]
    have freq : ∃ᶠ s in atTop, s ∈ listSupport A ∧ xvec S s = xvec S (index S v) :=
      Nat.frequently_atTop_iff_infinite.mpr hinf
    exact Filter.frequently_inf_principal.mpr
      (freq.mono fun s hs' => ⟨hs'.1, by rw [hs'.2]; exact mem_of_mem_nhds hU⟩)
  · rw [← dil_eq_index, xvec_dil hs, hvp]
    simp

/-! ### (ii) ⇒ (i) from finitely many components -/

/-- A totally disconnected set with finitely many connected components is finite (the last step of
the printed proof of (i) ⇔ (ii); compactness is not needed). -/
theorem finite_of_components {X : Type} [TopologicalSpace X] {T : Set X}
    (htd : IsTotallyDisconnected T) (hfin : (connectedComponentIn T '' T).Finite) : T.Finite := by
  refine Set.Finite.of_finite_image hfin fun x hx y hy hxy => ?_
  have sub := htd (connectedComponentIn T x) (connectedComponentIn_subset T x)
    isPreconnected_connectedComponentIn
  have hy' : y ∈ connectedComponentIn T x := by
    rw [show connectedComponentIn T x = connectedComponentIn T y from hxy]
    exact mem_connectedComponentIn hy
  exact sub (mem_connectedComponentIn hx) hy'

/-- **(ii) ⇒ (i), conditional on finitely many components** (which assertion (a) provides): a
totally disconnected trace with finitely many connected components is finite. -/
theorem trace_finite_of_ii {L : Labels} {I : Type} (A : I → L → RowRing S) (p : ℕ)
    (htd : IsTotallyDisconnected (trace A p))
    (hcomp : (connectedComponentIn (trace A p) '' trace A p).Finite) : (trace A p).Finite :=
  finite_of_components htd hcomp

/-! ### Toward (i) ⇒ (iii) and (c): the expansion of the proof -/

/-- A nonzero coefficient of a product comes from nonzero coefficients of the factors. -/
theorem supp_mul {f g : RowRing S} {a : S →₀ ℕ} (h : MvPowerSeries.coeff a (f * g) ≠ 0) :
    ∃ x y : S →₀ ℕ, x + y = a ∧ MvPowerSeries.coeff x f ≠ 0 ∧ MvPowerSeries.coeff y g ≠ 0 := by
  rw [MvPowerSeries.coeff_mul] at h
  obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  exact ⟨x, y, hxy, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

theorem erase_self {x : S →₀ ℕ} {pS : S} (hx : x pS = 0) : x.erase pS = x := by
  ext ℓ
  rw [Finsupp.erase_apply]
  split_ifs with h
  · rw [h, hx]
  · rfl

/-- The powers of the restriction `D = Q|_{X_p=0}` have no `X_p` and degree `≤ m deg Q`. -/
theorem pow_restrict (pS : S) (Q : MvPolynomial S K) (m : ℕ) (x : S →₀ ℕ)
    (h : MvPowerSeries.coeff x (((restrictP pS Q : MvPolynomial S K) : RowRing S) ^ m) ≠ 0) :
    x pS = 0 ∧ size x ≤ m * Q.totalDegree := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one] at h
    have : x = 0 := by
      by_contra hx
      exact h (by simp [hx])
    subst this
    simp [size]
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := supp_mul h
    obtain ⟨p₁, s₁⟩ := ih x₁ h₁
    rw [MvPolynomial.coeff_coe, coeff_restrictP] at h₂
    have p₂ : x₂ pS = 0 := by
      by_contra hne
      exact h₂ (by simp [hne])
    have hQ : Q.coeff x₂ ≠ 0 := by simpa [p₂] using h₂
    have s₂ := size_le_totalDegree hQ
    refine ⟨by rw [← hx, Finsupp.add_apply, p₁, p₂], ?_⟩
    rw [← hx, size_add]
    calc size x₁ + size x₂ ≤ m * Q.totalDegree + Q.totalDegree := add_le_add s₁ s₂
      _ = (m + 1) * Q.totalDegree := by ring

/-- **The expansion at the beginning of the proof of Proposition 9.3.** Let `Q B = N` with `Q`, `N`
polynomials and `D = Q|_{X_p=0}`. Then `D^{k+1} F_k`, `F_k = [X_p^k] B`, is a polynomial of
degree at most `C₀ (k+1)` in the variables `X_ℓ`, `ℓ ≠ p`, with `C₀ = max(deg N, deg Q)`: every
exponent `a` of `D^{a_p+1} B` satisfies `|a'| ≤ C₀ (a_p + 1)` (the coefficients of `D^{k+1} B`
with `X_p`-degree `k` are those of `D^{k+1} F_k`, as `D` has no `X_p`). The printed proof expands
`1/Q` in powers of `X_p Q_1/D`; here an induction on `k` through `D B = N − (Q − D) B`. -/
theorem expansion (pS : S) {B : RowRing S} {N Q : MvPolynomial S K}
    (eq : (Q : RowRing S) * B = N) (a : S →₀ ℕ)
    (h : MvPowerSeries.coeff a
      (((restrictP pS Q : MvPolynomial S K) : RowRing S) ^ (a pS + 1) * B) ≠ 0) :
    size (a.erase pS) ≤ max N.totalDegree Q.totalDegree * (a pS + 1) := by
  set c := max N.totalDegree Q.totalDegree
  set D : MvPolynomial S K := restrictP pS Q
  set R : MvPolynomial S K := Q - D
  have hc1 : N.totalDegree ≤ c := le_max_left _ _
  have hc2 : Q.totalDegree ≤ c := le_max_right _ _
  have hQ : (Q : RowRing S) = (D : RowRing S) + (R : RowRing S) := by
    rw [← MvPolynomial.coe_add]
    congr 1
    simp [R]
  have hDB : (D : RowRing S) * B = (N : RowRing S) - (R : RowRing S) * B := by
    rw [hQ, add_mul] at eq
    exact eq_sub_of_add_eq eq
  have hR : ∀ e, MvPowerSeries.coeff e (R : RowRing S) ≠ 0 → e pS ≠ 0 ∧ Q.coeff e ≠ 0 := by
    intro e he
    rw [MvPolynomial.coeff_coe] at he
    have : R.coeff e = Q.coeff e - D.coeff e := by simp [R]
    rw [this, coeff_restrictP] at he
    by_cases hp : e pS = 0
    · simp [hp] at he
    · refine ⟨hp, ?_⟩
      simpa [hp] using he
  suffices H : ∀ k, ∀ b : S →₀ ℕ, b pS = k →
      MvPowerSeries.coeff b ((D : RowRing S) ^ (k + 1) * B) ≠ 0 → size (b.erase pS) ≤ c * (k + 1) from
    H _ a rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro b hb hne
  have ident : (D : RowRing S) ^ (k + 1) * B =
      (D : RowRing S) ^ k * N - (R : RowRing S) * ((D : RowRing S) ^ k * B) := by
    calc (D : RowRing S) ^ (k + 1) * B = (D : RowRing S) ^ k * ((D : RowRing S) * B) := by ring
      _ = (D : RowRing S) ^ k * ((N : RowRing S) - (R : RowRing S) * B) := by rw [hDB]
      _ = _ := by ring
  rw [ident, map_sub] at hne
  by_cases h1 : MvPowerSeries.coeff b ((D : RowRing S) ^ k * (N : RowRing S)) ≠ 0
  · obtain ⟨x, y, hxy, hx, hy⟩ := supp_mul h1
    obtain ⟨-, sx⟩ := pow_restrict pS Q k x hx
    rw [MvPolynomial.coeff_coe] at hy
    have sy := size_le_totalDegree hy
    calc size (b.erase pS) ≤ size b := size_erase_le b pS
      _ = size x + size y := by rw [← hxy, size_add]
      _ ≤ k * c + c := add_le_add (sx.trans (Nat.mul_le_mul_left _ hc2)) (sy.trans hc1)
      _ = c * (k + 1) := by ring
  · have h2 : MvPowerSeries.coeff b ((R : RowRing S) * ((D : RowRing S) ^ k * B)) ≠ 0 := by
      intro z
      rw [not_not.mp h1, z, sub_zero] at hne
      exact hne rfl
    obtain ⟨e, b₁, heb, he, hb₁⟩ := supp_mul h2
    obtain ⟨ep, eQ⟩ := hR e he
    have se : size e ≤ c := (size_le_totalDegree eQ).trans hc2
    set k' := b₁ pS with hk'
    have hk : k = e pS + k' := by rw [← hb, ← heb, Finsupp.add_apply]
    obtain ⟨d, hd⟩ : ∃ d, k = d + (k' + 1) := ⟨k - (k' + 1), by omega⟩
    have split : (D : RowRing S) ^ k * B =
        (D : RowRing S) ^ d * ((D : RowRing S) ^ (k' + 1) * B) := by
      rw [hd, pow_add, mul_assoc]
    rw [split] at hb₁
    obtain ⟨x, y, hxy, hx, hy⟩ := supp_mul hb₁
    obtain ⟨px, sx⟩ := pow_restrict pS Q d x hx
    have hyp : y pS = k' := by rw [hk', ← hxy, Finsupp.add_apply, px, zero_add]
    have sy := ih k' (by omega) y hyp hy
    rw [← heb, ← hxy, Finsupp.erase_add, Finsupp.erase_add, erase_self px, size_add, size_add]
    have se' : size (e.erase pS) ≤ c := (size_erase_le e pS).trans se
    have sx' : size x ≤ d * c := sx.trans (Nat.mul_le_mul_left _ hc2)
    calc size (e.erase pS) + (size x + size (y.erase pS)) ≤ c + (d * c + c * (k' + 1)) :=
          add_le_add se' (add_le_add sx' sy)
      _ = c * (k + 1) := by rw [hd]; ring

end
end CandidateI.Thin.TraceTest
