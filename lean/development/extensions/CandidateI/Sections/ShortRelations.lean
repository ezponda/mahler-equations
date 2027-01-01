import CandidateI.Trace.PrintedFamilies
import CandidateI.Thin.FinalMain

/-!
# Article I, Lemma 9.7 (`thinnr`): no short relations; where it enters Theorem 9.2 (Remark 9.15)

* `NoShortRelations`: the condition (thinNR), word for word.
* `lemma_9_7_of_ev`: Lemma 9.7 for the printed families, with Lemma 3.3 (`ev`) as a hypothesis.
  The version whose only hypothesis is input (a) is in `CandidateI.Sections.ShortRelationsInputs`.
* `NoRelationsStatement S`: the statement of Lemma 9.7 for the alphabet `S`, as a proposition.
* `theorem_9_2_of_noRelations`: Theorem 9.2 (a), (b), (c) from the statement of Lemma 9.7 alone.
  This is the assertion of Remark 9.15 that Lemma 3.3 enters only through Lemma 9.7.
No external input is used in this module.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset NumberField
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Thin.Final CandidateI.Trace.PrintedFamilies

namespace CandidateI.Sections
noncomputable section

/-- **(thinNR)**: no `x ∈ ℤ^m` has `D_i ∣ x_i`, `|x_i| ≤ H^{1+3σ}` for all `i` and
`0 < |x_1 + ⋯ + x_m| ≤ H^{3σ}`. -/
def NoShortRelations (σ H : ℝ) {m : ℕ} (D : Fin m → ℕ) : Prop :=
  ¬ ∃ x : Fin m → ℤ, (∀ i, (D i : ℤ) ∣ x i ∧ |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) ∧
    0 < |((∑ i, x i : ℤ) : ℝ)| ∧ |((∑ i, x i : ℤ) : ℝ)| ≤ H ^ (3 * σ)

theorem noShortRelations_iff (σ H : ℝ) {m : ℕ} (D : Fin m → ℕ) :
    NoShortRelations σ H D ↔ NRAt σ H D := by
  constructor
  · intro h x hd hb ne
    by_contra le
    exact h ⟨x, fun i => ⟨hd i, hb i⟩, abs_pos.2 (by exact_mod_cast ne), not_lt.1 le⟩
  · rintro h ⟨x, hx, pos, le⟩
    refine absurd le (not_le.2 (h x (fun i => (hx i).1) (fun i => (hx i).2) ?_))
    have := abs_pos.1 pos
    exact_mod_cast this

/-- **Lemma 9.7** (No short relations; label `thinnr`), from Lemma 3.3 (`ev`).
`T` is the union `𝒮` of the supports, with trace `{x^{(1)}, …, x^{(g)}}` at `p`; `𝔉_j`, `Δ_j`, `D_{j,i}` and
`m = g + 1` are as in Lemma 9.6 for the printed choice of `τ_j, ν_j, κ_j`. If `0 < σ ≤ Δ_j²/(100(m+1))` then
(thinNR) holds for `𝔉_j` at every large `H`.
Uses: Lemma 3.3 as the hypothesis `hev`. -/
theorem lemma_9_7_of_ev {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (hev : MinimalSumsHypothesis S)
    {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    {τ ν κ : ℕ → ℝ} (h : PrintedChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) :
    let m : ℕ := g + 1
    let Δ : ℝ := 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)
    ∀ σ : ℝ, 0 < σ → σ ≤ Δ ^ 2 / (100 * ((m : ℝ) + 1)) → ∀ᶠ H : ℝ in atTop,
      NoShortRelations σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) := by
  intro m Δ σ hσ le
  have hF := famChoice_of_printed S hS hT pS xt htr h
  have hxt : ∀ l, xt l ∈ Fam.simplex S := fun l => limSupport_sub S hS hT (xt_mem S pS xt htr l).1
  have hi := fam_i S hS hT pS xt htr hc hF hj
  have hτ0 := hF.tau_pos S pS xt j hj.le
  have hτ1 := hF.tau_le_c S pS xt hj.le
  have hκ1 := hF.kappa_le_one S pS xt hc hj
  have hΔ : 0 < 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i) := by linarith [hi.1]
  have nr := no_relations S hS hev (m := g + 1) hΔ hσ le (one_le_cS S hS) _ hi.2.2.1
    (fun i => beta_le_one S pS xt hxt (hF.ν_pos j hj).le hτ0.le (by linarith)
      (hF.κ_pos j hj).le (by linarith) i)
    (by ring) (fun H i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H))
    (fun H hH i => le_D S hS _ (by linarith)) (fun H i => Dfun_pos S hS _ _)
    (fun H i => bS_Dfun S hS _ _)
  exact nr.mono fun H hH => (noShortRelations_iff _ _ _).2 hH

/-- The statement of Lemma 9.7 for the alphabet `S`: for every set `T` of positive integers with prime
factors in `S`, with finite trace at `p ∈ S`, and every printed family of Lemma 9.6 (`PrintedChoice`). -/
def NoRelationsStatement (S : Finset ℕ) : Prop :=
  ∀ (T : Set ℕ), Smooth S T → ∀ (pS : S) (g : ℕ) (xt : Fin g → S → ℝ),
    limSupport S T ∩ {y | y pS = 0} = Set.range xt →
    ∀ (c : ℝ), c ≤ 1 / 2 → ∀ (N : ℕ) (τ ν κ : ℕ → ℝ), PrintedChoice S T pS xt c N τ ν κ →
    ∀ j < N, ∀ σ : ℝ, 0 < σ →
      σ ≤ (1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)) ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1)) →
      ∀ᶠ H : ℝ in atTop,
        NoShortRelations σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H))

/-- `NoRelationsStatement S` is the conclusion of `lemma_9_7_of_ev`. -/
theorem noRelations_of_ev (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hev : MinimalSumsHypothesis S) :
    NoRelationsStatement S := fun _ hT pS _ xt htr _ hc _ _ _ _ h _ hj =>
  lemma_9_7_of_ev hS hev hT pS xt htr hc h hj

/-! ### Theorem 9.2 from the statement of Lemma 9.7 -/

/-- The scales of (b), from the statement of Lemma 9.7. -/
theorem scales_of_noRelations (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    (nr : NoRelationsStatement S) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (N : ℕ) :
    ∃ (τ ν κ : ℕ → ℝ) (σ : ℝ), FamChoice S T pS xt c N τ ν κ ∧ 0 < σ ∧
      ∃ H₁ : ℝ, ∀ H : ℝ, H₁ ≤ H → ∀ j : Fin N, NRAt σ H (fun i =>
        Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) := by
  have small : ∀ t : ℝ, 0 < t → 0 < t / (4 * ((g : ℝ) + 1)) ∧ t / (4 * ((g : ℝ) + 1)) ≤ t / (4 * ((g : ℝ) + 1)) :=
    fun t ht => ⟨by positivity, le_rfl⟩
  obtain ⟨τ, ν, κ, -, -, -, hP⟩ := printedChoice_exists S hS hT pS xt htr (half_pos hc0) (half_lt_self hc0)
    (fun t => t / (4 * ((g : ℝ) + 1))) (fun t => t / (4 * ((g : ℝ) + 1))) small small N
  have hF := famChoice_of_printed S hS hT pS xt htr hP
  let Δ : ℕ → ℝ := fun j => 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)
  have hΔ : ∀ j < N, 0 < Δ j := fun j hj => by
    have h1 := (fam_i S hS hT pS xt htr hc hF hj).1
    have h2 := hF.tau_pos S pS xt j hj.le
    change τ j / 2 ≤ Δ j at h1
    linarith
  obtain ⟨σ, hσ, hσΔ⟩ : ∃ σ : ℝ, 0 < σ ∧
      ∀ j < N, σ ≤ Δ j ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1)) := by
    have : ∀ n ≤ N, ∃ σ : ℝ, 0 < σ ∧
        ∀ j < n, σ ≤ Δ j ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | succ n ih =>
        intro hn
        obtain ⟨σ, a, b⟩ := ih (by omega)
        have p : 0 < Δ n ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1)) :=
          div_pos (pow_pos (hΔ n (by omega)) 2) (by positivity)
        refine ⟨min σ (Δ n ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1))), lt_min a p, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact (min_le_left _ _).trans (b j hj)
        · exact min_le_right _ _
    exact this N le_rfl
  have hNR : ∀ᶠ H : ℝ in atTop, ∀ j : Fin N, NRAt σ H (fun i =>
      Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) := by
    rw [Filter.eventually_all]
    exact fun j => (nr T hT pS g xt htr c hc N τ ν κ hP j j.isLt σ hσ (hσΔ j j.isLt)).mono
      fun H h => (noShortRelations_iff _ _ _).1 h
  obtain ⟨H₁, h⟩ := Filter.eventually_atTop.mp hNR
  exact ⟨τ, ν, κ, σ, hF, hσ, H₁, h⟩

/-- The linear bound for the adapted list, from the statement of Lemma 9.7. -/
theorem adapted_of_noRelations {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B)
    (fin : (limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0}).Finite)
    {E₁ : Type} [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (nr : NoRelationsStatement S) : AdaptedBound φ (values51 φ α fun j => action hs (B j)) 1 := by
  refine bound_of_nonconstant v φ _ le_rfl fun u hu E₀ _ => ?_
  by_cases pos : 0 < a + r
  swap
  · exact ⟨E₀, inferInstance, le_rfl, 0, le_rfl, fun R₀ d _ => absurd d (degree_empty pos R₀)⟩
  obtain ⟨g, xt, hxt⟩ : ∃ (g : ℕ) (xt : Fin g → S → ℝ),
      limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt := by
    obtain ⟨g, f, -, hf⟩ := fin.fin_param
    exact ⟨g, f, hf.symm⟩
  obtain ⟨E, nf, le, c, N, Kd, hc0, hc, hK, h⟩ :=
    transferBound S hs L a r B p hp pos ad g xt hxt E₁ v φ α nz lt u hu E₀
  have sm := listSupport_smooth hs B
  obtain ⟨τ, ν, κ, σ, hF, hσ, H₁, hNR⟩ := scales_of_noRelations S hs sm ⟨p, hp⟩ xt hxt nr hc0 hc N
  obtain ⟨H₀, C₂, bd⟩ := h τ ν κ hF σ hσ
  let H₂ := max 0 (max H₀ H₁)
  have h20 : 0 ≤ H₂ := le_max_left _ _
  refine ⟨E, nf, le, max C₂ 0 * (H₂ + Kd + 1),
    mul_nonneg (le_max_right _ _) (by linarith), fun R₀ d du => ?_⟩
  have l0 := ell_nonneg R₀
  let X := max H₂ (Kd * ell R₀)
  have hX : 0 ≤ X := h20.trans (le_max_left _ _)
  have cX : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have c1 : H₂ ≤ (⌈X⌉₊ : ℝ) := (le_max_left _ _).trans cX
  have key := bd ⌈X⌉₊ (((le_max_left _ _).trans (le_max_right _ _)).trans c1)
    (hNR _ (((le_max_right _ _).trans (le_max_right _ _)).trans c1)) R₀ d du
    ((le_max_right _ _).trans cX)
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) key
  have c2 : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX).le
  have c3 : X ≤ H₂ + Kd * ell R₀ := max_le (by nlinarith) (by linarith)
  rw [Real.rpow_one]
  calc C₂ * (⌈X⌉₊ : ℝ) ≤ max C₂ 0 * (⌈X⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ max C₂ 0 * ((H₂ + Kd + 1) * (1 + ell R₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        nlinarith [mul_nonneg h20 l0]
    _ = _ := by ring

/-- **Remark 9.15**, first assertion: Theorem 9.2 (a), (b), (c) follows from the statement of Lemma 9.7, with no
other use of Lemma 3.3; (a) and (c) do not use the hypothesis (`CandidateI.Thin.Final.thin_ac_proved`). -/
theorem theorem_9_2_of_noRelations
    (nr : ∀ S : Alphabet, PrimeSet S → NoRelationsStatement S) : Theorem92 := by
  intro S hs L I _ A reg p hp fin E₁ _ _ v φ α nz lt y hy
  obtain ⟨hA, hC⟩ := thin_ac_proved S hs L I A reg p hp fin E₁ v φ α nz lt y hy
  refine ⟨hA, ?_, hC⟩
  obtain ⟨S', hs', hpS, a, r, B, ad, fin', ⟨D⟩⟩ := reduction_exists hs A reg hp fin φ lt y hy
  intro u hu E₀ _
  obtain ⟨M, -, h⟩ := bound_from_adapted D (s := 1) le_rfl
    (adapted_of_noRelations hs' hpS ad fin' v φ nz lt (nr S' hs')) u hu E₀
  refine ⟨M, fun R du out => ?_⟩
  have := h R du (by rw [← idealForms_eq hs A reg α]; exact out)
  rwa [Real.rpow_one] at this

end
end CandidateI.Sections
