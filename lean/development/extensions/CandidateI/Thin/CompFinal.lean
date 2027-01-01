import CandidateI.Thin.CompScale
import CandidateI.Thin.CompOrderT

/-!
# `thinrank_order`: Proposition `thinrank` with the order bound from Theorem `fixedorder`

Article I-R9, Proposition `thinrank` and the order of choices of Section `thinplan`
(`paper/thin.tex`). `thinrank_scale` with `hord0`, `hord` discharged by `order_tails`
(Theorem `fixedorder` for the tuple `gT y f ζ`, degree `2d`):

* List stage: `S`, `T`, `p`, the trace points, `ζ`, `q = p^e`, `c`; the actual functions `𝐲`,
  `𝐟` with `TupleInput S (gT y f ζ)` (the input of `fixedorder`); `C_{2d}` comes from
  `fixedorder` and depends only on these and `d`.
* Degree stage: `J > J₀ = 2C_{2d} + 2` (printed: `J > 2C_{2d} + 2`), `N`, `L = (k+1)d`.
* Families stage: `FamChoice`, `σ`, `η`.
* Scale: all large `H` with (NR).

The prefixes at scale `H` (`τ_𝐲 H`, `τ_𝐟 H`) are rational with a common denominator `D_H`,
`D_H(0) ≠ 0`, numerator and denominator degrees `≤ m_H`, `2d m_H ≤ H` (printed: degree
`O(H/M²)`, truncation step of Lemma `transfer`); the tails `𝐲 − τ_𝐲 H`, `𝐟 − τ_𝐟 H` satisfy the
printed support statements. These are the remaining hypotheses, together with `TupleInput`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries Filter Topology Real ArticleI
open CandidateI.Thin.Fam

/-- **Proposition `thinrank` with the order bound from Theorem `fixedorder`.** -/
theorem thinrank_order (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {s r k' d k t : ℕ} (hk : k = k' + 1) (ht : t = s + r) (hd : 0 < d)
    {α : K} (hα : α ≠ 0) (ζ : Fin (k' + 1) → K) {e q : ℕ} (hqe : q = (pS : ℕ) ^ e)
    (hζ : ∀ i, ζ i ^ q = 1) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (y : Fin s → Series) (f : Fin r → Series) (hg : TupleInput S (gT y f ζ))
    (τy : ℝ → Fin s → Series) (τf : ℝ → Fin r → Series) (Dp : ℝ → Polynomial K)
    (Np : ℝ → Fin s ⊕ (Fin k' × Fin r) → Polynomial K) (mp : ℝ → ℕ)
    (hpre : ∀ᶠ H : ℝ in atTop, (Dp H).eval 0 ≠ 0 ∧ (Dp H).natDegree ≤ mp H ∧
      (∀ i, (Np H i).natDegree ≤ mp H) ∧
      (∀ i, (Dp H : Series) * gT (τy H) (τf H) ζ i = (Np H i : Series)) ∧
      ((mp H * (2 * d) : ℕ) : ℝ) ≤ H)
    (hyT : ∀ᶠ H : ℝ in atTop, ∀ σ' n, PowerSeries.coeff n (y σ' - τy H σ') ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s' ∧
        c * Real.log H ≤ (s'.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ))
    (hfT : ∀ᶠ H : ℝ in atTop, ∀ ρ n, PowerSeries.coeff n (f ρ - τf H ρ) ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s') :
    ∃ J₀ : ℝ, ∀ J : ℝ, J₀ < J → ∀ N : ℕ, 0 < N → ∀ τ ν κ : ℕ → ℝ,
      FamChoice S T pS xt c N τ ν κ → ∀ σ η : ℝ, 0 < σ → 0 < η → η < 1 / 10 →
      (400 * (4 * (((k' + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N →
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
                  (X ^ (p.1.1 : ℕ) * (ynu (fun σ' => y σ' - τy H σ') p.1.2 *
                    fmu (fun ρ => f ρ - τf H ρ) p.2.2)))) := by
  obtain ⟨Cd, hC⟩ := order_tails (hS : PrimeSet S) y f ζ hg d
  refine ⟨2 * Cd + 2, fun J hJ N hN τ ν κ hF σ η hσ hη hη' hNL => ?_⟩
  have hCd : (0 : ℝ) ≤ Cd := Nat.cast_nonneg _
  have hJ0 : 0 < J := by linarith
  have hord_all : ∀ᶠ H : ℝ in atTop, ∀ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) →
      (∀ cf : ↥Ef × Sym (Option (Fin s)) d → K, cf ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J * H ∧
        PowerSeries.coeff w (∑ a, cf a • (X ^ (a.1 : ℕ) * ynu (fun σ' => y σ' - τy H σ') a.2))
          ≠ 0) ∧
      (∀ cf : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d → K, cf ≠ 0 →
        ∃ w : ℕ, (w : ℝ) ≤ J * H ∧
          PowerSeries.coeff w (∑ x, cf x • ((X ^ (x.1.1 : ℕ) *
            ynu (fun σ' => y σ' - τy H σ') x.1.2) *
              Dlam (fun i ρ => rescale (ζ i) (f ρ - τf H ρ)) x.2)) ≠ 0) := by
    filter_upwards [hpre, eventually_ge_atTop (max 1 (Cd : ℝ))] with H hP hH
    obtain ⟨hd0, hdm, hn, frac, hmH⟩ := hP
    have hH1 : 1 ≤ H := le_trans (le_max_left _ _) hH
    have hHC : (Cd : ℝ) ≤ H := le_trans (le_max_right _ _) hH
    intro Ef hEf
    have hEf' : ∀ j ∈ Ef, j ≤ ⌊H⌋₊ := fun j hj => Nat.le_floor (hEf j hj)
    obtain ⟨h0, h1⟩ := hC (τy H) (τf H) (Dp H) (Np H) (mp H) hd0 hdm hn frac ⌊H⌋₊ Ef hEf'
    have hbound : ∀ w : ℕ, w ≤ Cd * (⌊H⌋₊ + mp H * (2 * d) + 1) → (w : ℝ) ≤ J * H := by
      intro w hw
      have hw' : (w : ℝ) ≤ Cd * ((⌊H⌋₊ : ℝ) + ((mp H * (2 * d) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hw
      have hfl : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le (by linarith)
      have h2 : (Cd : ℝ) * ((⌊H⌋₊ : ℝ) + ((mp H * (2 * d) : ℕ) : ℝ) + 1) ≤ Cd * (2 * H + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hCd
      have h3 : (Cd : ℝ) * (2 * H + 1) ≤ (2 * Cd + 2) * H := by nlinarith
      have h4 : (2 * (Cd : ℝ) + 2) * H ≤ J * H := mul_le_mul_of_nonneg_right hJ.le (by linarith)
      linarith
    refine ⟨fun cf hcf => ?_, fun cf hcf => ?_⟩
    · obtain ⟨w, hw, hcw⟩ := h0 cf hcf
      exact ⟨w, hbound w hw, hcw⟩
    · obtain ⟨w, hw, hcw⟩ := h1 cf hcf
      exact ⟨w, hbound w hw, hcw⟩
  exact thinrank_scale S hS hT pS xt htr hk ht hd hα ζ hqe hζ hc0 hc hN hF hJ0 hσ hη hη' hNL
    (fun H σ' => y σ' - τy H σ') (fun H ρ => f ρ - τf H ρ) hyT hfT
    (hord_all.mono fun _ h Ef hEf => (h Ef hEf).1) (hord_all.mono fun _ h Ef hEf => (h Ef hEf).2)

end CandidateI.Thin.Comp
