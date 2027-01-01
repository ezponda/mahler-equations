import CandidateI.Thin.ThinPhase

/-!
# Lemma `thinphase` as printed (standalone), for the families of Lemma `thinfam`

Article I-R9, Lemma `thinphase` (`paper/thin.tex`).

`phases`: for all large `H`, for families `D_{j,i}` with exponents `β_{j,i}` (`β ≤ 1`,
`Σ(1 − β) ≤ 1`, `H^β/c_S ≤ D ≤ H^β`) satisfying (NR) at `H`, and every `θ₀`, there are
`θ_1, …, θ_N` with `‖θ_j − θ₀‖ ≤ H^{-σ}` and `‖nθ_j‖ ≤ H^{-σ/2}` whenever `n ≤ 2JH` is divisible
by some `D_{j,i}`.

`phases_fam`: the printed statement for the families `D_{j,i} = D(b'_{j,i})` of `thinfam`: for
every `n ∈ 𝒩` there is `E(n)` with `|E(n)| ≤ 1`, `E(n) = ∅` if `n` is clean, and
`‖nθ_j‖ ≤ H^{-σ/2}` for `j ∉ E(n)` (`E(n)` is the set of families none of whose members divides
`n`; it is contained in the printed `E(n)`).
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Filter Topology Real I4Contacto.Angles

/-- **Lemma `thinphase`** for given families (the box of each family and the bound on `‖nθ_j‖`). -/
theorem phases {m N : ℕ} {σ J cS : ℝ} (hσ : 0 < σ) (hcS : 0 < cS) :
    ∀ᶠ H : ℝ in atTop, ∀ (D : Fin N → Fin m → ℕ) (β : Fin N → Fin m → ℝ),
      (∀ j i, β j i ≤ 1) → (∀ j, ∑ i, (1 - β j i) ≤ 1) → (∀ j i, 0 < D j i) →
      (∀ j i, H ^ β j i / cS ≤ D j i) → (∀ j i, (D j i : ℝ) ≤ H ^ β j i) →
      (∀ j, NRAt σ H (D j)) → ∀ θ₀ : ℝ, ∃ θ : Fin N → ℝ,
        (∀ j, circleDistance (θ j - θ₀) ≤ H ^ (-σ)) ∧
        ∀ n : ℕ, (n : ℝ) ≤ 2 * J * H → ∀ j, (∃ i, D j i ∣ n) →
          circleDistance ((n : ℝ) * θ j) ≤ H ^ (-(σ / 2)) := by
  have hJ := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < σ / 2)).eventually_ge_atTop
    (2 * J * cS)
  filter_upwards [box_eventually (m := m) hσ, hJ, eventually_gt_atTop 1] with H hbox hJH hH
  intro D β hβ1 hsum hDpos hDlow hDup hNR θ₀
  have hθ := fun j => hbox (D j) (β j) (hβ1 j) (hsum j) (hDup j) (hNR j) θ₀
  choose θ hθ0 hθi using hθ
  refine ⟨θ, fun j => (hθ0 j).le, fun n hn j hj => ?_⟩
  obtain ⟨i, hi⟩ := hj
  exact good hH hi (hDpos j i) hn (hDlow j i) hcS (hθi j i).le hJH

namespace Fam

variable (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT htr in
/-- **Lemma `thinphase`** for the families of Lemma `thinfam`, as printed. -/
theorem phases_fam {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) (q : ℕ) {J σ : ℝ} (hJ : 0 < J) (hσ : 0 < σ) :
    ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin N, NRAt σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i)
        (Real.log H))) →
      ∀ θ₀ : ℝ, ∃ θ : Fin N → ℝ, (∀ j, circleDistance (θ j - θ₀) ≤ H ^ (-σ)) ∧
        ∀ n ∈ wit S T J H, ∃ E : Finset (Fin N), E.card ≤ 1 ∧
          (n ∈ clean S T pS q c J H → E = ∅) ∧
          ∀ j, j ∉ E → circleDistance ((n : ℝ) * θ j) ≤ H ^ (-(σ / 2)) := by
  classical
  have hxt : ∀ l, xt l ∈ simplex S := fun l =>
    limSupport_sub S hS hT (xt_mem S pS xt htr l).1
  filter_upwards [phases (m := g + 1) (N := N) (J := J) hσ (cS_pos S hS),
    fam_iii S hS hT pS xt htr hc hF q hJ, eventually_ge_atTop 1] with H hph hiii hH1
  intro hNR θ₀
  have hH0 : 0 < H := by linarith
  let D : Fin N → Fin (g + 1) → ℕ := fun j i =>
    Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)
  let β : Fin N → Fin (g + 1) → ℝ := fun j i => beta S pS xt (ν j) (τ j) (κ j) i
  have hν1 : ∀ j : Fin N, ν j ≤ 1 := fun j => hF.nu_le_one S pS xt hc j.isLt
  have hκ1 : ∀ j : Fin N, κ j ≤ 1 / 2 := fun j => hF.kappa_le_one S pS xt hc j.isLt
  have hτ1 : ∀ j : Fin N, τ j < c := fun j => hF.tau_le_c S pS xt j.isLt.le
  have hτ0 : ∀ j : Fin N, 0 < τ j := fun j => hF.tau_pos S pS xt j j.isLt.le
  have hsum : ∀ j : Fin N, ∑ i, (1 - β j i) ≤ 1 := by
    intro j
    show ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i) ≤ 1
    have := (fam_i S hS hT pS xt htr hc hF j.isLt).1
    linarith [hτ0 j]
  obtain ⟨θ, hθ0, hθn⟩ := hph D β (fun j i => beta_le_one S pS xt hxt (hF.ν_pos j j.isLt).le
      (hτ0 j).le (by linarith [hτ1 j]) (hF.κ_pos j j.isLt).le (by linarith [hκ1 j]) i)
    hsum (fun j i => Dfun_pos S hS _ _)
    (fun j i => le_D S hS (bprime S pS xt (ν j) (τ j) (κ j) i) hH0)
    (fun j i => D_le S hS (b := bprime S pS xt (ν j) (τ j) (κ j) i)
      (bprime_nonneg S pS xt hxt (hν1 j) (hτ0 j).le (by linarith [hκ1 j]) i) hH1)
    hNR θ₀
  refine ⟨θ, hθ0, fun n hn => ?_⟩
  obtain ⟨hn0, hnJ, s, hsT, hBs, hsn⟩ := hn
  have hsle : (s : ℝ) ≤ 2 * J * H :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hsn) hnJ
  refine ⟨Finset.univ.filter (fun j => ¬ ∃ i, D j i ∣ n), ?_, ?_, ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn (fun j : Fin N => (j : ℕ)) ?_
      Fin.val_injective.injOn) (hiii s hsT hBs hsle).1
    intro j hj
    rw [Finset.coe_filter] at hj
    rw [Finset.coe_filter]
    exact ⟨Finset.mem_range.mpr j.isLt, fun ⟨i, hi⟩ => hj.2 ⟨i, hi.trans hsn⟩⟩
  · intro hcl
    obtain ⟨hn0', _, s', ⟨hs'T, hBs', hs'n⟩, hcl'⟩ := hcl
    have hs'le : (s' : ℝ) ≤ 2 * J * H :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0' hs'n) hnJ
    have h2 := (hiii s' hs'T hBs' hs'le).2 hcl'
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨i, hi⟩ := h2 j j.isLt
    exact hj ⟨i, hi.trans hs'n⟩
  · intro j hj
    rw [Finset.mem_filter, not_and, not_not] at hj
    exact hθn n hnJ j (hj (Finset.mem_univ j))

end Fam

end CandidateI.Thin
