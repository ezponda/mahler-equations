import CandidateI.Thin.CompFinal
import CandidateI.Thin.CompTails

/-!
# `thinrank_tails`: Proposition `thinrank` for the tails of dilation `≥ B`

Article I, Section `thinplan` ("The share of `p` in `𝐲`", "Tails") and Proposition
`thinrank` (`papers/I/thin.tex`). `thinrank_order` with the tails `𝐲° = tailB (E_𝐲) B`,
`𝐟° = tailB (E_𝐟) B` at `B = H/M^{|S|+2}`, and the support hypotheses discharged by `tails_hyT`
(from (F2) on the supports of `𝐲`, `c ≤ c_y/2`) and `tails_hfT`.

Remaining hypotheses: the trace data (`Smooth S T`, the trace points `htr`), the dilation
expansions of `𝐲`, `𝐟` over `T_σ ⊆ 𝒮 = T`, the inequality (F2), `TupleInput S (gT y f ζ)` (the
input of Theorem `fixedorder`: (F1) and the independence of the classes of (`thintuple`)), and
the rationality of the prefixes `𝐲 − 𝐲°`, `𝐟 − 𝐟°` with a common denominator of degree
`m_H`, `2d m_H ≤ H` (`hpre`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries Filter Topology Real ArticleI
open CandidateI.Thin.Fam

/-- **Proposition `thinrank` for the tails of dilation `≥ B` of the adapted basis.** -/
theorem thinrank_tails (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {s r k' d k t : ℕ} (hk : k = k' + 1) (ht : t = s + r) (hd : 0 < d)
    {α : K} (hα : α ≠ 0) (ζ : Fin (k' + 1) → K) {e q : ℕ} (hqe : q = (pS : ℕ) ^ e)
    (hζ : ∀ i, ζ i ^ q = 1) {c cy Cy : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hcy : 0 < cy)
    (hccy : c ≤ cy / 2)
    (y : Fin s → Series) (f : Fin r → Series) (hg : TupleInput S (gT y f ζ))
    {Ty : Fin s → Set ℕ} (hTy : ∀ σ, Ty σ ⊆ T) (Ey : ∀ σ, DilExp (Ty σ) (y σ))
    (Efn : ∀ ρ, DilExp T (f ρ))
    (hF2 : ∀ σ, ∀ u ∈ Ty σ,
      cy * Real.log u - Cy ≤ (u.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ))
    (Dp : ℝ → Polynomial K) (Np : ℝ → Fin s ⊕ (Fin k' × Fin r) → Polynomial K) (mp : ℝ → ℕ)
    (hpre : ∀ᶠ H : ℝ in atTop, (Dp H).eval 0 ≠ 0 ∧ (Dp H).natDegree ≤ mp H ∧
      (∀ i, (Np H i).natDegree ≤ mp H) ∧
      (∀ i, (Dp H : Series) * gT (fun σ => y σ - tailB (Ey σ) (Bscale S H))
        (fun ρ => f ρ - tailB (Efn ρ) (Bscale S H)) ζ i = (Np H i : Series)) ∧
      ((mp H * (2 * d) : ℕ) : ℝ) ≤ H) :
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
                  (X ^ (p.1.1 : ℕ) * (ynu (fun σ' => tailB (Ey σ') (Bscale S H)) p.1.2 *
                    fmu (fun ρ => tailB (Efn ρ) (Bscale S H)) p.2.2)))) := by
  have hyT := tails_hyT S pS hTy Ey hcy hccy hF2
  let τy : ℝ → Fin s → Series := fun H σ => y σ - tailB (Ey σ) (Bscale S H)
  let τf : ℝ → Fin r → Series := fun H ρ => f ρ - tailB (Efn ρ) (Bscale S H)
  have hyT' : ∀ᶠ H : ℝ in atTop, ∀ σ' n, PowerSeries.coeff n (y σ' - τy H σ') ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s' ∧
        c * Real.log H ≤ (s'.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ) := by
    filter_upwards [hyT] with H hH
    intro σ' n hn
    have he : y σ' - τy H σ' = tailB (Ey σ') (Bscale S H) := sub_sub_cancel _ _
    rw [he] at hn
    exact hH σ' n hn
  have hfT' : ∀ᶠ H : ℝ in atTop, ∀ ρ n, PowerSeries.coeff n (f ρ - τf H ρ) ≠ 0 →
      0 < n ∧ ∃ s', Witness S T H n s' := by
    refine Eventually.of_forall fun H ρ n hn => ?_
    have he : f ρ - τf H ρ = tailB (Efn ρ) (Bscale S H) := sub_sub_cancel _ _
    rw [he] at hn
    exact tails_hfT S Efn H ρ n hn
  obtain ⟨J₀, hJ₀⟩ := thinrank_order S hS hT pS xt htr hk ht hd hα ζ hqe hζ hc0 hc y f hg
    τy τf Dp Np mp hpre hyT' hfT'
  refine ⟨J₀, fun J hJ N hN τ ν κ hF σ η hσ hη hη' hNL => ?_⟩
  filter_upwards [hJ₀ J hJ N hN τ ν κ hF σ η hσ hη hη' hNL] with H hH hNR
  obtain ⟨Ef, h1, h2, h4, h3⟩ := hH hNR
  refine ⟨Ef, h1, h2, h4, ?_⟩
  have hy : (fun σ' => y σ' - τy H σ') = fun σ' => tailB (Ey σ') (Bscale S H) :=
    funext fun _ => sub_sub_cancel _ _
  have hf : (fun ρ => f ρ - τf H ρ) = fun ρ => tailB (Efn ρ) (Bscale S H) :=
    funext fun _ => sub_sub_cancel _ _
  rw [hy, hf] at h3
  exact h3

end CandidateI.Thin.Comp
