import CandidateI.Thin.ThinPhase

/-!
# Tails of dilation `≥ B` and their supports on witnesses

Article I-R9, Section `thinplan`, paragraphs "The share of `p` in `𝐲`" and "Tails"
(`paper/thin.tex`). A function of the adapted basis is a sum of complete terms indexed by the
dilations `s ∈ 𝒮`, the term of dilation `s` having its coefficients on the multiples of `s`
(`DilExp`). The tail at `B` keeps the terms with `s ≥ B` (`tailB`); the prefix is the rest.

* `tailB_witness`: every index in the support of the tail has a witness (`s ∈ 𝒮`, `s ≥ B`,
  `s ∣ n`), and is positive.
* `val_eventually`: if `ν_p(s) log p ≥ c_y log s − C_y` on the support (fact (F2), "share of `p`
  in `𝐲`") and `c ≤ c_y/2`, then for all large `H` every `s ≥ B = H/M^{|S|+2}` has
  `c_y log s − C_y ≥ cM`.
* `tails_hyT`, `tails_hfT`: the two support hypotheses of `thinrank_scale` / `thinrank_order`
  for the tails `tailB (E σ) (B H)`.

Not formalized here: that the functions of the adapted basis of a list in normal form have such
expansions with `𝒮` the union of the supports of their symbols, the inequality (F2) itself, and
the rationality of the prefixes with a common denominator of degree `O(H/M²)` (hypothesis
`hpre` of `thinrank_order`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Filter Real
open CandidateI.Thin.Fam

variable {K : Type*} [Field K]

/-- A dilation expansion of `F` over `T`: terms `term s`, the coefficients of `term s` lying on
the multiples of `s` and vanishing unless `s ∈ T`, with `[n]F = Σ_{s ∣ n} [n] term s` for
`n > 0`. -/
structure DilExp (T : Set ℕ) (F : K⟦X⟧) where
  term : ℕ → K⟦X⟧
  term_supp : ∀ s n, coeff n (term s) ≠ 0 → s ∈ T ∧ s ∣ n
  coeff_eq : ∀ n, 0 < n → coeff n F = ∑ s ∈ n.divisors, coeff n (term s)

/-- The tail at `B`: the terms of dilation `s ≥ B`. -/
noncomputable def tailB {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) : K⟦X⟧ :=
  PowerSeries.mk fun n => ∑ s ∈ n.divisors.filter (fun s : ℕ => B ≤ (s : ℝ)), coeff n (E.term s)

/-- The prefix at `B`: the terms of dilation `s < B` (for `n > 0`). -/
theorem coeff_prefix {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) {n : ℕ} (hn : 0 < n) :
    coeff n (F - tailB E B) =
      ∑ s ∈ n.divisors.filter (fun s : ℕ => ¬ B ≤ (s : ℝ)), coeff n (E.term s) := by
  rw [map_sub, E.coeff_eq n hn, tailB, coeff_mk, ← Finset.sum_filter_add_sum_filter_not
    n.divisors (fun s : ℕ => B ≤ (s : ℝ))]
  ring

theorem tailB_witness {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) {n : ℕ}
    (hn : coeff n (tailB E B) ≠ 0) : 0 < n ∧ ∃ s, s ∈ T ∧ B ≤ s ∧ s ∣ n := by
  rw [tailB, coeff_mk] at hn
  obtain ⟨s, hs, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.mem_filter] at hs
  have hn0 : n ≠ 0 := fun h => by subst h; simp at hs
  obtain ⟨hsT, hsn⟩ := E.term_supp s n hc
  exact ⟨Nat.pos_of_ne_zero hn0, s, hsT, hs.2, hsn⟩

/-- For all large `H`, every `s ≥ B = H/(log H)^{|S|+2}` has `c_y log s − C_y ≥ c log H`,
provided `c ≤ c_y/2`. -/
theorem val_eventually (S : Finset ℕ) {cy Cy c : ℝ} (hcy : 0 < cy) (hc : c ≤ cy / 2) :
    ∀ᶠ H : ℝ in atTop, ∀ s : ℕ, Bscale S H ≤ s → c * Real.log H ≤ cy * Real.log s - Cy := by
  have hs0 : (0 : ℝ) < S.card + 2 := by positivity
  have h1 : ∀ᶠ u : ℝ in atTop, Real.log u ≤ 1 / (4 * ((S.card : ℝ) + 2)) * u := by
    have hb := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (4 * ((S.card : ℝ) + 2))
      by positivity)
    filter_upwards [hb, eventually_ge_atTop 1] with u hu hu1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1), id_eq,
      abs_of_nonneg (by linarith)] at hu
    exact hu
  have h2 : ∀ᶠ u : ℝ in atTop, Cy ≤ cy / 4 * u :=
    (eventually_ge_atTop (4 * Cy / cy)).mono fun u hu => by
      rw [div_le_iff₀ hcy] at hu
      linarith
  filter_upwards [Real.tendsto_log_atTop.eventually h1, Real.tendsto_log_atTop.eventually h2,
    eventually_gt_atTop 1] with H hl1 hl2 hH1
  intro s hs
  have hH0 : 0 < H := by linarith
  have hL : 0 < Real.log H := Real.log_pos hH1
  have hB : 0 < Bscale S H := by unfold Bscale; positivity
  have hsB : (0 : ℝ) < s := lt_of_lt_of_le hB hs
  have hlogs : Real.log (Bscale S H) ≤ Real.log s := Real.log_le_log hB hs
  have hlogB : Real.log (Bscale S H) =
      Real.log H - ((S.card : ℝ) + 2) * Real.log (Real.log H) := by
    unfold Bscale
    rw [Real.log_div hH0.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have key : ((S.card : ℝ) + 2) * Real.log (Real.log H) ≤ Real.log H / 4 := by
    have h := mul_le_mul_of_nonneg_left hl1 hs0.le
    have he : ((S.card : ℝ) + 2) * (1 / (4 * ((S.card : ℝ) + 2)) * Real.log H) =
        Real.log H / 4 := by
      field_simp
    linarith
  have hls : Real.log H - Real.log H / 4 ≤ Real.log s := by rw [hlogB] at hlogs; linarith
  have h3 : cy * (Real.log H - Real.log H / 4) ≤ cy * Real.log s :=
    mul_le_mul_of_nonneg_left hls hcy.le
  have h4 : c * Real.log H ≤ cy / 2 * Real.log H := mul_le_mul_of_nonneg_right hc hL.le
  linarith

/-- The support hypothesis on the tails of `𝐲` (`hyT` of `thinrank_scale`), from dilation
expansions over `T_σ ⊆ 𝒮` and the inequality (F2) `ν_p(s) log p ≥ c_y log s − C_y` on `T_σ`. -/
theorem tails_hyT (S : Finset ℕ) {T : Set ℕ} (pS : S) {s : ℕ} {Ty : Fin s → Set ℕ}
    (hTy : ∀ σ, Ty σ ⊆ T) {y : Fin s → K⟦X⟧} (E : ∀ σ, DilExp (Ty σ) (y σ)) {cy Cy c : ℝ}
    (hcy : 0 < cy) (hc : c ≤ cy / 2)
    (hF2 : ∀ σ, ∀ t ∈ Ty σ, cy * Real.log t - Cy ≤ (t.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ)) :
    ∀ᶠ H : ℝ in atTop, ∀ σ n, coeff n (tailB (E σ) (Bscale S H)) ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s' ∧
        c * Real.log H ≤ (s'.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ) := by
  filter_upwards [val_eventually S hcy hc (Cy := Cy)] with H hv
  intro σ n hn
  obtain ⟨hn0, t, htT, hBt, htn⟩ := tailB_witness (E σ) _ hn
  exact ⟨hn0, t, ⟨hTy σ htT, hBt, htn⟩, (hv t hBt).trans (hF2 σ t htT)⟩

/-- The support hypothesis on the tails of `𝐟` (`hfT` of `thinrank_scale`). -/
theorem tails_hfT (S : Finset ℕ) {T : Set ℕ} {r : ℕ} {f : Fin r → K⟦X⟧}
    (E : ∀ ρ, DilExp T (f ρ)) (H : ℝ) :
    ∀ ρ n, coeff n (tailB (E ρ) (Bscale S H)) ≠ 0 → 0 < n ∧ ∃ s', Witness S T H n s' := by
  intro ρ n hn
  obtain ⟨hn0, t, htT, hBt, htn⟩ := tailB_witness (E ρ) _ hn
  exact ⟨hn0, t, htT, hBt, htn⟩

/-- The tail is `F` minus the prefix. -/
theorem sub_prefix {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) :
    F - (F - tailB E B) = tailB E B := sub_sub_cancel F _

end CandidateI.Thin.Comp
