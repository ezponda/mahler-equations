import CandidateI.Thin.CompPrinted2
import CandidateI.Thin.ThinPhase

/-!
# `thinrank_scale`: Proposition `thinrank` at the scale `H`

Article I-R9, Section `thinranksec` and Proposition `thinrank` (`paper/thin.tex`): the pairwise
conclusion of `Fam.phases_packets_fam` (Lemmas `thinfam`, `thinphase`, `thinpack`) is fed into
`thinrank_printed`, with `𝓐 = 𝒩 = wit`, `𝓐^cl = 𝒩^cl = clean`, `G = ⌊(log H)²⌋`,
`D = ηG/50`, `J₀ = JH`, `R = ⌊2JH⌋ + 1`, `L = (k + 1)d`.

The side conditions are proved here for all large `H`: members of `𝒩` are `≥ B ≥ ηG/50`
(`wit_ge_B`, `scales_eventually`), `2D ≤ G` (from `η < 1/10`), `JH + 2D ≤ R`, `|ℰ| ≥ c₀H/G > 0`.
The supports of the tails are taken in the printed form ("paragraph on tails"): every index in
the support of a tail of `𝐲` has a witness `s` with `ν_p(s) log p ≥ cM`, every index in the
support of a tail of `𝐟` has a witness. From these, with `q = p^e` and `cM > log q`, the
statement derives `𝐲° (ζz) = 𝐲°(z)` (`q ∣ n` on the support), that the tails of `𝐲` lie on clean
indices, and that `F_i − F_1` lies on clean indices (`clean_of_rot_diff`).

Remaining hypotheses: the series data (the two support statements, eventually in `H`) and the
order bound (`hord0`, `hord`, for every `ℰ ⊂ [0, H]`), which `CompOrder` discharges from
Theorem `fixedorder`. The quantifier order is the printed one: every datum of the first four
stages is fixed before `∀ᶠ H`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries Filter Topology Real
open CandidateI.Thin.Fam

variable {K : Type*} [Field K]

/-- Members of `𝒩` are at least `B`. -/
theorem wit_ge_B (S : Finset ℕ) {T : Set ℕ} {J H : ℝ} {n : ℕ} (hn : n ∈ wit S T J H) :
    Bscale S H ≤ n := by
  obtain ⟨hn0, -, s, -, hBs, hsn⟩ := hn
  exact hBs.trans (by exact_mod_cast Nat.le_of_dvd hn0 hsn)

/-- The scales for all large `H`: `G ≥ 1`, `ηG/50 ≤ B`, `JH + 2ηG/50 ≤ ⌊2JH⌋ + 1`,
`JH < ⌊2JH⌋ + 1`, `H > 0`. -/
theorem scales_eventually (S : Finset ℕ) {J η : ℝ} (hJ : 0 < J) (hη' : η < 1 / 10) :
    ∀ᶠ H : ℝ in atTop, 0 < scaleG H ∧ η * scaleG H / 50 ≤ Bscale S H ∧
      J * H + 2 * (η * scaleG H / 50) ≤ ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) ∧
      J * H < ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) ∧ 0 < H := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := S.card + 4)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hJ
  filter_upwards [h1, h2, eventually_gt_atTop (Real.exp 1)] with H hH1 hH2 hHe
  have hH0 : 0 < H := lt_trans (Real.exp_pos 1) hHe
  have hlog : 1 < Real.log H := by rw [Real.lt_log_iff_exp_lt hH0]; exact hHe
  have hl2 : 1 ≤ Real.log H ^ 2 := one_le_pow₀ hlog.le
  have hG : (scaleG H : ℝ) ≤ Real.log H ^ 2 := Nat.floor_le (by positivity)
  have hGn : (0 : ℝ) ≤ scaleG H := Nat.cast_nonneg _
  have hp4 : 0 < Real.log H ^ (S.card + 4) := by positivity
  have hp2 : 0 < Real.log H ^ (S.card + 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp4, id_eq, abs_of_pos hH0, one_mul] at hH1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), id_eq,
    abs_of_pos hH0] at hH2
  have hηG : η * scaleG H ≤ scaleG H / 10 := by nlinarith
  have hfl : 2 * J * H < ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hJH : 0 < J * H := mul_pos hJ hH0
  refine ⟨Nat.floor_pos.mpr hl2, ?_, ?_, ?_, hH0⟩
  · unfold Bscale
    rw [le_div_iff₀ hp2]
    have he : Real.log H ^ 2 * Real.log H ^ (S.card + 2) = Real.log H ^ (S.card + 4) := by
      rw [← pow_add]; ring_nf
    calc η * scaleG H / 50 * Real.log H ^ (S.card + 2)
        ≤ Real.log H ^ 2 * Real.log H ^ (S.card + 2) := by
          apply mul_le_mul_of_nonneg_right _ hp2.le; linarith
      _ = Real.log H ^ (S.card + 4) := he
      _ ≤ H := hH1
  · linarith
  · linarith

/-- `J₀ + ηG/50 + G < R` for all large `H`, with `J₀ = JH`, `G = ⌊(log H)²⌋`, `R = ⌊2JH⌋ + 1`
(the range hypothesis of `thintransfer_rank`). -/
theorem range_eventually {J η : ℝ} (hJ : 0 < J) (hη' : η < 1 / 10) :
    ∀ᶠ H : ℝ in atTop,
      J * H + η * scaleG H / 50 + scaleG H < ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) := by
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (half_pos hJ)
  filter_upwards [h2, eventually_gt_atTop (1 : ℝ)] with H hH2 hH1
  have hH0 : 0 < H := by linarith
  have hG : (scaleG H : ℝ) ≤ Real.log H ^ 2 := Nat.floor_le (by positivity)
  have hGn : (0 : ℝ) ≤ scaleG H := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), id_eq,
    abs_of_pos hH0] at hH2
  have hηG : η * scaleG H ≤ scaleG H / 10 := by nlinarith
  have hfl : 2 * J * H < ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hJH : 0 < J * H := mul_pos hJ hH0
  linarith

/-- The clean members of `𝒩` are members of `𝒩` (`Cl ⊆ A` in `thinrank_printed`). -/
theorem clean_sub_wit (S : Finset ℕ) (T : Set ℕ) (pS : S) (q : ℕ) (c J H : ℝ) :
    clean S T pS q c J H ⊆ wit S T J H := fun _ ⟨h0, h1, s, hw, _⟩ => ⟨h0, h1, s, hw⟩

/-- An index divisible by a witness `s` with `ν_p(s) log p > log p^e` is divisible by `p^e`. -/
theorem dvd_of_valuation {p e s n : ℕ} (hp : p.Prime) (hsn : s ∣ n) {x : ℝ}
    (hlq : Real.log ((p ^ e : ℕ) : ℝ) < x) (hv : x ≤ (s.factorization p : ℝ) * Real.log p) :
    p ^ e ∣ n := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have he : e < s.factorization p := by
    have h : (e : ℝ) * Real.log p < (s.factorization p : ℝ) * Real.log p := by
      rw [Nat.cast_pow, Real.log_pow] at hlq; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h hlp.le
  exact (Nat.pow_dvd_pow p he.le).trans ((Nat.ordProj_dvd s p).trans hsn)

/-- If `p^e ∤ n` and `s ∣ n`, then `p^{ν_p(s)} ≤ p^e`. -/
theorem small_val_of_not_dvd {p e s n : ℕ} (hp : p.Prime) (hsn : s ∣ n) (hn : ¬ p ^ e ∣ n) :
    p ^ s.factorization p ≤ p ^ e := by
  by_contra h
  have h' : e < s.factorization p := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (not_le.mp h)
  exact hn ((Nat.pow_dvd_pow p h'.le).trans ((Nat.ordProj_dvd s p).trans hsn))

theorem le_of_lt_floor_succ {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : n < ⌊x⌋₊ + 1) : (n : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp hn)

/-- `F_i − F_1` lies on clean indices through degree `2JH`: its coefficient at `n` is
`(ζ_i^n − ζ_1^n)[n]f°`, zero when `q ∣ n`; otherwise every witness of `n` has `p^{ν_p(s)} ≤ q`. -/
theorem clean_of_rot_diff (S : Finset ℕ) {T : Set ℕ} (pS : S) (hp : (pS : ℕ).Prime) {e q : ℕ}
    (hqe : q = (pS : ℕ) ^ e) {c J H : ℝ} (hJH : 0 ≤ 2 * J * H) {a b : K} (ha : a ^ q = 1)
    (hb : b ^ q = 1) {f : K⟦X⟧}
    (hf : ∀ n, PowerSeries.coeff n f ≠ 0 → 0 < n ∧ ∃ s, Witness S T H n s) :
    SuppOn (⌊2 * J * H⌋₊ + 1) (clean S T pS q c J H) (rescale a f - rescale b f) := by
  intro n hn hc
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← sub_mul] at hc
  have hnJ := le_of_lt_floor_succ hJH hn
  obtain ⟨hn0, s, hw⟩ := hf n (right_ne_zero_of_mul hc)
  by_cases hq : q ∣ n
  · obtain ⟨m, rfl⟩ := hq
    rw [pow_mul, pow_mul, ha, hb, one_pow, sub_self, zero_mul] at hc
    exact absurd rfl hc
  · refine ⟨hn0, hnJ, s, hw, Or.inl ?_⟩
    rw [hqe] at hq ⊢
    exact small_val_of_not_dvd hp hw.2.2 hq

/-- **Proposition `thinrank` at the scale `H`.** The data of the first four stages are fixed
(list: `S`, `T`, `p`, the trace points, `ζ`, `q = p^e`, `c`; point: `α`, `η`; degree: `d`,
`L = (k+1)d`, `J`, `N`; families: `FamChoice`, `σ`). For all large `H` at which every family
satisfies (NR), there is `ℰ ⊂ [0, H]` with `|ℰ| ≥ c₀H/G` and
`R_d ≥ c₁ (H/G) d^{t − r/k}`, `c₁ = c₀/(k (t−r)! ((k−1)r)!^{1/k})`, where `R_d` is the dimension
of the span of the observations of the columns `z^j (𝐲°)^ν (𝐟°)^μ` for the packets of `ℰ`.
Hypotheses on the tails `𝐲° = y H`, `𝐟° = fo H`: the printed support statements (eventually in
`H`) and the order bound for every `ℰ ⊂ [0, H]`. -/
theorem thinrank_scale (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {s r k' d k t : ℕ} (hk : k = k' + 1) (ht : t = s + r) (hd : 0 < d)
    {α : K} (hα : α ≠ 0) (ζ : Fin (k' + 1) → K) {e q : ℕ} (hqe : q = (pS : ℕ) ^ e)
    (hζ : ∀ i, ζ i ^ q = 1) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) {N : ℕ} (hN : 0 < N)
    {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ) {J : ℝ} (hJ : 0 < J)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hη' : η < 1 / 10)
    (hNL : (400 * (4 * (((k' + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N)
    (y : ℝ → Fin s → K⟦X⟧) (fo : ℝ → Fin r → K⟦X⟧)
    (hyT : ∀ᶠ H : ℝ in atTop, ∀ σ' n, PowerSeries.coeff n (y H σ') ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s' ∧
        c * Real.log H ≤ (s'.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ))
    (hfT : ∀ᶠ H : ℝ in atTop, ∀ ρ n, PowerSeries.coeff n (fo H ρ) ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s')
    (hord0 : ∀ᶠ H : ℝ in atTop, ∀ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) →
      ∀ cf : ↥Ef × Sym (Option (Fin s)) d → K, cf ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J * H ∧
        PowerSeries.coeff w (∑ a, cf a • (X ^ (a.1 : ℕ) * ynu (y H) a.2)) ≠ 0)
    (hord : ∀ᶠ H : ℝ in atTop, ∀ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) →
      ∀ cf : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d → K, cf ≠ 0 →
        ∃ w : ℕ, (w : ℝ) ≤ J * H ∧
          PowerSeries.coeff w (∑ m, cf m • ((X ^ (m.1.1 : ℕ) * ynu (y H) m.1.2) *
            Dlam (fun i ρ => rescale (ζ i) (fo H ρ)) m.2)) ≠ 0) :
    ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin N, NRAt σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i)
        (Real.log H))) →
      ∃ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (Ef.card : ℝ) ∧
        (∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums (wit S T J H) ((k' + 2) * d),
          ∀ n' ∈ Sums (wit S T J H) ((k' + 2) * d),
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
            |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
              (q : ℤ) ∣ (n : ℤ) - n' ∧
              (n ∈ Sums (clean S T pS q c J H) ((k' + 2) * d) →
                n' ∈ Sums (clean S T pS q c J H) ((k' + 2) * d) → j + n = j' + n')) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) /
            (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) *
            (H / scaleG H) * (d : ℝ) ^ ((t : ℝ) - r / k) ≤
          finrank K (Submodule.span K (Set.range
            fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
              ob (pk (pfSet Ef (wit S T J H) ((k' + 2) * d) (⌊2 * J * H⌋₊ + 1))
                  (scaleG H) (J * H)) α
                (X ^ (p.1.1 : ℕ) * (ynu (y H) p.1.2 * fmu (fo H) p.2.2)))) := by
  classical
  have hp : (pS : ℕ).Prime := hS _ pS.2
  have hq0 : 0 < q := hqe ▸ pow_pos hp.pos e
  have hlq : ∀ᶠ H : ℝ in atTop, Real.log q < c * Real.log H :=
    (Real.tendsto_log_atTop.const_mul_atTop hc0).eventually_gt_atTop _
  filter_upwards [Fam.phases_packets_fam (L := (k' + 2) * d) S hS hT pS xt htr hc hN hF hq0 hJ
      hσ hη hη' hNL,
    scales_eventually S hJ hη', hyT, hfT, hord0, hord, hlq] with H hPP hsc hyH hfH ho0 ho hlqH
  intro hNR
  obtain ⟨hG0, hDB, hR, hJR, hH0⟩ := hsc
  obtain ⟨P, hPH, hPc, hPpw⟩ := hPP hNR
  have hce : (0 : ℝ) < ⌈200 * π * q / η⌉₊ := by
    have : 0 < 200 * π * q / η := by
      have : (0 : ℝ) < q := by exact_mod_cast hq0
      positivity
    exact_mod_cast Nat.ceil_pos.mpr this
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hc₀ : (0 : ℝ) < 9 / (672 * q * ⌈200 * π * q / η⌉₊) := by positivity
  have hGR : (0 : ℝ) < scaleG H := by exact_mod_cast hG0
  have hE0 : 0 < P.card := by
    have : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hPc
    exact_mod_cast this
  have hJH : 0 ≤ 2 * J * H := by positivity
  have hCl : clean S T pS q c J H ⊆ wit S T J H := clean_sub_wit S T pS q c J H
  have hDG : 2 * (η * scaleG H / 50) ≤ (scaleG H : ℝ) := by nlinarith
  have hAD : ∀ a ∈ wit S T J H, η * scaleG H / 50 ≤ (a : ℝ) := fun a ha =>
    hDB.trans (wit_ge_B S ha)
  have hy : ∀ σ', SuppOn (⌊2 * J * H⌋₊ + 1) (wit S T J H) (y H σ') := by
    intro σ' n hn hc
    obtain ⟨hn0, s', hw, -⟩ := hyH σ' n hc
    exact ⟨hn0, le_of_lt_floor_succ hJH hn, s', hw⟩
  have hf : ∀ ρ, SuppOn (⌊2 * J * H⌋₊ + 1) (wit S T J H) (fo H ρ) := by
    intro ρ n hn hc
    obtain ⟨hn0, s', hw⟩ := hfH ρ n hc
    exact ⟨hn0, le_of_lt_floor_succ hJH hn, s', hw⟩
  have hyq : ∀ σ' n, PowerSeries.coeff n (y H σ') ≠ 0 → q ∣ n := by
    intro σ' n hc
    obtain ⟨-, s', hw, hv⟩ := hyH σ' n hc
    rw [hqe] at hlqH ⊢
    exact dvd_of_valuation hp hw.2.2 hlqH hv
  have hyc : ∀ σ', SuppOn (⌊2 * J * H⌋₊ + 1) (clean S T pS q c J H) (y H σ') := by
    intro σ' n hn hc
    obtain ⟨hn0, s', hw, hv⟩ := hyH σ' n hc
    exact ⟨hn0, le_of_lt_floor_succ hJH hn, s', hw, Or.inr hv⟩
  have hdc : ∀ p : Fin (k' + 1) × Fin r, SuppOn (⌊2 * J * H⌋₊ + 1) (clean S T pS q c J H)
      (rescale (ζ p.1) (fo H p.2) - rescale (ζ ⟨0, Nat.succ_pos k'⟩) (fo H p.2)) := fun p =>
    clean_of_rot_diff S pS hp hqe hJH (hζ _) (hζ _) (hfH p.2)
  exact ⟨P, hPH, hPc, hPpw, thinrank_printed hk ht hd hα (y H) (fo H) ζ hq0 hζ P hE0
    (wit S T J H) (clean S T pS q c J H) hCl (Nat.cast_nonneg _) hDG hR hJR hPpw hAD hy hf hyq
    hyc hdc (ho0 P hPH) (ho P hPH) hc₀.le hH0.le hGR hPc⟩

end CandidateI.Thin.Comp
