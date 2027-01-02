import Mathlib

/-!
# Lemma `thinfam` (families of regions)

Article I, Sections `thindef` and `thinfamsec` (`papers/I/thin.tex`).

## Objects (as printed)
* `S` is a finite set of primes, `p ∈ S` is given as `pS : S`; coordinates are indexed by `S`.
* `x(s) = (ν_ℓ(s) log ℓ / log s)_{ℓ ∈ S}` (`xvec`), `ν_ℓ = Nat.factorization`.
* `𝒮 ⊂ ℕ` is a set of positive `S`-smooth integers (the union of the supports, `Smooth`).
* `Λ` (`limSupport`) is the set of limit points of `x(s)` as `s → ∞` in `𝒮`: the cluster
  points of `x` along the filter `atTop ⊓ 𝓟 𝒮` (in `ℝ^S`, cluster points along a countably
  generated filter are the sequential limit points).
* `Δ_S` (`simplex`), the region `{x ≥ b}` in `Δ_S` (`region`) and its interior relative to
  `Δ_S` (`relInt`, the interior in the subspace topology of `Δ_S`).
* The trace `Λ_p = Λ ∩ {x_p = 0}` is the finite set `{x^{(1)}, ..., x^{(g)}}` (`htr`: it equals
  the range of `xt : Fin g → ℝ^S`); `m = g + 1`.
* The family `𝔉_j` has the anchors `b_{j,l} = (1 − ν_j)x^{(l)}` (`l < g`) and
  `b_{j,m} = τ_j e_p` (the last index of `Fin (g+1)`), `anchor`; `O_j` is the union of the
  relative interiors of their regions (`regions`); `b'_{j,i} = (1 − κ_j) b_{j,i}` (`bprime`),
  `β_{j,i} = ‖b'_{j,i}‖₁` (`beta`), `D(b) = ∏_ℓ ℓ^{⌊b_ℓ M / log ℓ⌋}` (`Dfun`, with `M = log H`),
  `B = H/M^{s₀}`, `s₀ = |S| + 2` (`Bscale`).

The indices of the families are `j = 0, ..., N − 1` (the printed `1, ..., N`); the printed
`τ_1` is `τ 0`. The recursive choices of the printed lemma are the hypotheses bundled in
`FamChoice`: `0 < τ_0 < c`, `ν_j, κ_j ∈ (0, τ_j/(4m)]`, `0 < τ_{j+1} < τ_j` and `τ_{j+1} < y_p`
for every `y ∈ Λ \ O_j` (the printed "smaller than the minimum of `x_p` on it"). We also
assume the printed `c ≤ 1/2` (`c = min(1/2, c_y/2)`).

## Results
* `fam_compact`, `fam_disjoint`: `Λ \ O_j` is compact and disjoint from `{x_p = 0}`;
  `choice_exists`, `famChoice_exists`: the recursive choices are possible.
* `fam_i`: part (i). `fam_ii`, `fam_ii_all`: part (ii). `fam_iii`: part (iii).
* `D_le`, `le_D`: `H^{‖b‖₁}/c_S ≤ D(b) ≤ H^{‖b‖₁}`; `dvd_of_le`: the divisibility step of (iii).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology

noncomputable section

variable (S : Finset ℕ)

/-- `x(s) = (ν_ℓ(s) log ℓ / log s)_{ℓ ∈ S}`. -/
def xvec (s : ℕ) : S → ℝ := fun ℓ =>
  (s.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) / Real.log (s : ℝ)

/-- The simplex `Δ_S = {x ∈ [0,1]^S : Σ_ℓ x_ℓ = 1}`. -/
def simplex : Set (S → ℝ) := {y | (∀ ℓ, 0 ≤ y ℓ) ∧ ∑ ℓ, y ℓ = 1}

/-- `𝒮` consists of positive `S`-smooth integers. -/
def Smooth (T : Set ℕ) : Prop := ∀ s ∈ T, s ≠ 0 ∧ s.primeFactors ⊆ S

/-- The limiting support `Λ`: the limit points of `x(s)` as `s → ∞` in `𝒮 = T`. -/
def limSupport (T : Set ℕ) : Set (S → ℝ) := {y | MapClusterPt y (atTop ⊓ 𝓟 T) (xvec S)}

/-- The region `{x ≥ b}` in `Δ_S`. -/
def region (b : S → ℝ) : Set (S → ℝ) := {y | y ∈ simplex S ∧ ∀ ℓ, b ℓ ≤ y ℓ}

/-- The interior of the region `{x ≥ b}` relative to `Δ_S`. -/
def relInt (b : S → ℝ) : Set (S → ℝ) :=
  {y | y ∈ simplex S ∧ ∃ U : Set (S → ℝ), IsOpen U ∧ y ∈ U ∧ U ∩ simplex S ⊆ region S b}

/-- The vertex `e_p`. -/
def ep (pS : S) : S → ℝ := fun ℓ => if ℓ = pS then 1 else 0

/-- The anchors of a family: `(1 − ν) x^{(l)}` for `l < g`, and `τ e_p` for the last index. -/
def anchor (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) (i : Fin (g + 1)) : S → ℝ :=
  if h : (i : ℕ) < g then (1 - ν) • xt ⟨i, h⟩ else τ • ep S pS

/-- `O_j`: the union of the relative interiors of the regions of a family. -/
def regions (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) : Set (S → ℝ) :=
  ⋃ i, relInt S (anchor S pS xt ν τ i)

/-- The recursive choices of Lemma `thinfam` (indices `0, ..., N − 1`). -/
structure FamChoice (T : Set ℕ) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (c : ℝ) (N : ℕ)
    (τ ν κ : ℕ → ℝ) : Prop where
  τ0 : 0 < τ 0
  τc : τ 0 < c
  ν_pos : ∀ j < N, 0 < ν j
  ν_le : ∀ j < N, ν j ≤ τ j / (4 * ((g : ℝ) + 1))
  κ_pos : ∀ j < N, 0 < κ j
  κ_le : ∀ j < N, κ j ≤ τ j / (4 * ((g : ℝ) + 1))
  succ_pos : ∀ j < N, 0 < τ (j + 1)
  succ_lt : ∀ j < N, τ (j + 1) < τ j
  succ_min : ∀ j < N, ∀ y ∈ limSupport S T \ regions S pS xt (ν j) (τ j), τ (j + 1) < y pS

/-- `b'_{j,i} = (1 − κ_j) b_{j,i}`. -/
def bprime (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ κ : ℝ) (i : Fin (g + 1)) : S → ℝ :=
  (1 - κ) • anchor S pS xt ν τ i

/-- `β_{j,i} = ‖b'_{j,i}‖₁`. -/
def beta (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ κ : ℝ) (i : Fin (g + 1)) : ℝ :=
  ∑ ℓ, bprime S pS xt ν τ κ i ℓ

/-- `D(b) = ∏_{ℓ ∈ S} ℓ^{⌊b_ℓ M / log ℓ⌋}`. -/
def Dfun (b : S → ℝ) (M : ℝ) : ℕ :=
  ∏ ℓ : S, (ℓ : ℕ) ^ ⌊b ℓ * M / Real.log ((ℓ : ℕ) : ℝ)⌋₊

/-- `B = H / M^{s₀}` with `M = log H` and `s₀ = |S| + 2`. -/
def Bscale (H : ℝ) : ℝ := H / Real.log H ^ (S.card + 2)

/-! ### The coordinates `x(s)` and the limiting support -/

theorem prime_pos {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (ℓ : S) : (0 : ℝ) < Real.log (ℓ : ℕ) :=
  Real.log_pos (by exact_mod_cast (hS ℓ ℓ.2).one_lt)

theorem prod_eq {s : ℕ} (hs : s ≠ 0) (hsS : s.primeFactors ⊆ S) :
    s = ∏ ℓ : S, (ℓ : ℕ) ^ s.factorization ℓ := by
  rw [Finset.prod_coe_sort S (fun ℓ => ℓ ^ s.factorization ℓ)]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun _ _ => pow_zero _)

theorem log_eq_sum (hS : ∀ ℓ ∈ S, ℓ.Prime) {s : ℕ} (hs : s ≠ 0) (hsS : s.primeFactors ⊆ S) :
    Real.log (s : ℝ) = ∑ ℓ : S, (s.factorization ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) := by
  have h2 : (s : ℝ) = ∏ ℓ : S, ((ℓ : ℕ) : ℝ) ^ s.factorization ℓ := by
    conv_lhs => rw [prod_eq S hs hsS]
    push_cast
    rfl
  rw [h2, Real.log_prod (fun ℓ _ => pow_ne_zero _ (by exact_mod_cast (hS ℓ ℓ.2).ne_zero))]
  exact Finset.sum_congr rfl fun ℓ _ => Real.log_pow _ _

theorem xvec_mem (hS : ∀ ℓ ∈ S, ℓ.Prime) {s : ℕ} (hs : 2 ≤ s) (hsS : s.primeFactors ⊆ S) :
    xvec S s ∈ simplex S := by
  have hl : 0 < Real.log (s : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  refine ⟨fun ℓ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hl.le,
    ?_⟩
  unfold xvec
  rw [← Finset.sum_div, ← log_eq_sum S hS (by omega) hsS, div_self hl.ne']

theorem simplex_closed : IsClosed (simplex S) := by
  have : simplex S = (⋂ ℓ, {y : S → ℝ | 0 ≤ y ℓ}) ∩ {y | ∑ ℓ, y ℓ = 1} := by
    ext y
    simp [simplex]
  rw [this]
  exact (isClosed_iInter fun ℓ => isClosed_le continuous_const (continuous_apply ℓ)).inter
    (isClosed_eq (continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ) continuous_const)

theorem simplex_compact : IsCompact (simplex S) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (simplex_closed S) ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro ℓ
  refine ⟨hy.1 ℓ, ?_⟩
  rw [← hy.2]
  exact Finset.single_le_sum (fun i _ => hy.1 i) (Finset.mem_univ ℓ)

theorem limSupport_closed (T : Set ℕ) : IsClosed (limSupport S T) :=
  isClosed_setOfPred_clusterPt

theorem eventually_simplex (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) :
    ∀ᶠ s in atTop ⊓ 𝓟 T, xvec S s ∈ simplex S :=
  Filter.eventually_inf_principal.mpr <|
    (eventually_ge_atTop 2).mono fun s hs hsT => xvec_mem S hS hs (hT s hsT).2

theorem limSupport_sub (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) :
    limSupport S T ⊆ simplex S := by
  intro y hy
  have h := ClusterPt.mem_closure_of_mem hy _ (Filter.mem_map.mpr (eventually_simplex S hS hT))
  rwa [(simplex_closed S).closure_eq] at h

theorem limSupport_compact (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) :
    IsCompact (limSupport S T) :=
  (simplex_compact S).of_isClosed_subset (limSupport_closed S T) (limSupport_sub S hS hT)

/-- If an open set contains `Λ`, then `x(s)` lies in it for all large `s ∈ 𝒮`. -/
theorem eventually_mem (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    {U : Set (S → ℝ)} (hU : IsOpen U) (h : limSupport S T ⊆ U) :
    ∀ᶠ s in atTop ⊓ 𝓟 T, xvec S s ∈ U := by
  by_contra hne
  have hNe : (Filter.map (xvec S) (atTop ⊓ 𝓟 T) ⊓ 𝓟 Uᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro A hA
    by_contra hemp
    apply hne
    have hAU : A ⊆ U := fun y hy => by
      by_contra hyU
      exact hemp ⟨y, hy, hyU⟩
    exact Filter.mem_map.mp (Filter.mem_of_superset hA hAU)
  have hle : Filter.map (xvec S) (atTop ⊓ 𝓟 T) ⊓ 𝓟 Uᶜ ≤ 𝓟 (simplex S) :=
    inf_le_left.trans (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr (eventually_simplex S hS hT)))
  obtain ⟨y, -, hy⟩ := (simplex_compact S).exists_clusterPt hle
  have hy1 : y ∈ limSupport S T := hy.mono inf_le_left
  have hy2 : y ∈ closure Uᶜ := mem_closure_iff_clusterPt.mpr (hy.mono inf_le_right)
  rw [hU.isClosed_compl.closure_eq] at hy2
  exact hy2 (h hy1)

/-! ### Regions and relative interiors -/

theorem relInt_sub (b : S → ℝ) : relInt S b ⊆ region S b := by
  rintro y ⟨hy, U, -, hyU, hsub⟩
  exact hsub ⟨hyU, hy⟩

theorem mem_relInt {b : S → ℝ} {y : S → ℝ} (hy : y ∈ simplex S)
    (h : ∀ ℓ, 0 < b ℓ → b ℓ < y ℓ) : y ∈ relInt S b := by
  refine ⟨hy, ⋂ ℓ, {z | 0 < b ℓ → b ℓ < z ℓ}, ?_, ?_, ?_⟩
  · refine isOpen_iInter_of_finite fun ℓ => ?_
    by_cases hb : 0 < b ℓ
    · simp only [hb, true_implies]
      exact isOpen_lt continuous_const (continuous_apply ℓ)
    · simp only [hb, false_implies, Set.ofPred_true]
      exact isOpen_univ
  · exact Set.mem_iInter.mpr h
  · rintro z ⟨hz, hzs⟩
    refine ⟨hzs, fun ℓ => ?_⟩
    by_cases hb : 0 < b ℓ
    · exact (Set.mem_iInter.mp hz ℓ hb).le
    · exact (not_lt.mp hb).trans (hzs.1 ℓ)

theorem relInt_eq (b : S → ℝ) : ∃ V : Set (S → ℝ), IsOpen V ∧ relInt S b = simplex S ∩ V := by
  refine ⟨⋃₀ {U | IsOpen U ∧ U ∩ simplex S ⊆ region S b}, isOpen_sUnion fun U hU => hU.1, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, U, hU, hyU, hsub⟩
    exact ⟨hy, U, ⟨hU, hsub⟩, hyU⟩
  · rintro ⟨hy, U, ⟨hU, hsub⟩, hyU⟩
    exact ⟨hy, U, hU, hyU, hsub⟩

theorem regions_eq (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) :
    ∃ V : Set (S → ℝ), IsOpen V ∧ regions S pS xt ν τ = simplex S ∩ V := by
  choose V hV hEq using fun i => relInt_eq S (anchor S pS xt ν τ i)
  refine ⟨⋃ i, V i, isOpen_iUnion hV, ?_⟩
  unfold regions
  simp only [hEq, Set.inter_iUnion]

theorem anchor_trace (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) (l : Fin g) :
    anchor S pS xt ν τ (Fin.castSucc l) = (1 - ν) • xt l := by
  unfold anchor
  split_ifs with h
  · rfl
  · exact absurd (by rw [Fin.val_castSucc]; exact l.isLt) h

theorem anchor_last (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) :
    anchor S pS xt ν τ (Fin.last g) = τ • ep S pS := by
  unfold anchor
  split_ifs with h
  · simp at h
  · rfl

theorem ep_sum (pS : S) : ∑ ℓ, ep S pS ℓ = 1 := by
  unfold ep
  rw [Finset.sum_ite_eq' Finset.univ pS (fun _ => (1 : ℝ))]
  simp

/-- Points with `x_p > τ` lie in the relative interior of the broad region. -/
theorem mem_regions_big (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν : ℝ) {τ : ℝ} {y : S → ℝ}
    (hy : y ∈ simplex S) (hp : τ < y pS) : y ∈ regions S pS xt ν τ := by
  refine Set.mem_iUnion.mpr ⟨Fin.last g, ?_⟩
  rw [anchor_last]
  refine mem_relInt S hy fun ℓ hℓ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, ep] at hℓ ⊢
  by_cases h : ℓ = pS
  · subst h
    simpa using hp
  · simp [h] at hℓ

theorem not_mem_regions (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) {y : S → ℝ}
    (hy : y ∈ simplex S) (hn : y ∉ regions S pS xt ν τ) : y pS ≤ τ := by
  by_contra h
  exact hn (mem_regions_big S pS xt ν hy (not_le.mp h))

/-- The trace points lie in every `O_j` (for `0 < ν ≤ 1`). -/
theorem mem_regions_trace (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) {ν : ℝ} (τ : ℝ)
    (hν : 0 < ν) (l : Fin g) (hl : xt l ∈ simplex S) :
    xt l ∈ regions S pS xt ν τ := by
  refine Set.mem_iUnion.mpr ⟨Fin.castSucc l, ?_⟩
  rw [anchor_trace]
  refine mem_relInt S hl fun ℓ hℓ => ?_
  simp only [Pi.smul_apply, smul_eq_mul] at hℓ ⊢
  have h0 : 0 ≤ xt l ℓ := hl.1 ℓ
  have h1 : 0 < xt l ℓ := by
    by_contra h
    have : xt l ℓ = 0 := le_antisymm (not_lt.mp h) h0
    rw [this, mul_zero] at hℓ
    exact lt_irrefl _ hℓ
  nlinarith

/-- A point of a relative interior is above `(1 − κ/2)` times the anchor where it is positive. -/
theorem regions_sub_W (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {y : S → ℝ} (hy : y ∈ regions S pS xt ν τ) :
    ∃ i, ∀ ℓ, 0 < anchor S pS xt ν τ i ℓ → (1 - κ / 2) * anchor S pS xt ν τ i ℓ < y ℓ := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  refine ⟨i, fun ℓ hℓ => ?_⟩
  have := (relInt_sub S _ hi).2 ℓ
  nlinarith

/-! ### `Λ \ O_j` and the recursive choice -/

variable (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include htr in
theorem xt_mem (l : Fin g) :
    xt l ∈ limSupport S T ∧ xt l pS = 0 := by
  have : xt l ∈ limSupport S T ∩ {y | y pS = 0} := by
    rw [htr]
    exact ⟨l, rfl⟩
  exact this

include hS hT in
/-- `Λ \ O_j` is compact. -/
theorem fam_compact (ν τ : ℝ) : IsCompact (limSupport S T \ regions S pS xt ν τ) := by
  obtain ⟨V, hV, hEq⟩ := regions_eq S pS xt ν τ
  have : limSupport S T \ regions S pS xt ν τ = limSupport S T ∩ Vᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      refine ⟨hy, fun hv => hn ?_⟩
      rw [hEq]
      exact ⟨limSupport_sub S hS hT hy, hv⟩
    · rintro ⟨hy, hv⟩
      refine ⟨hy, fun hr => hv ?_⟩
      rw [hEq] at hr
      exact hr.2
  rw [this]
  exact (limSupport_compact S hS hT).inter_right hV.isClosed_compl

include hS hT htr in
/-- `Λ \ O_j` is disjoint from `{x_p = 0}` (for `0 < ν ≤ 1`). -/
theorem fam_disjoint {ν : ℝ} (τ : ℝ) (hν : 0 < ν) :
    ∀ y ∈ limSupport S T \ regions S pS xt ν τ, y pS ≠ 0 := by
  rintro y ⟨hy, hn⟩ h0
  have : y ∈ Set.range xt := by
    rw [← htr]
    exact ⟨hy, h0⟩
  obtain ⟨l, rfl⟩ := this
  exact hn (mem_regions_trace S pS xt τ hν l (limSupport_sub S hS hT hy))

include hS hT htr in
/-- The choice of `τ_{j+1}` is possible. -/
theorem choice_exists {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    ∃ τ', 0 < τ' ∧ τ' < τ ∧ ∀ y ∈ limSupport S T \ regions S pS xt ν τ, τ' < y pS := by
  by_cases hne : (limSupport S T \ regions S pS xt ν τ).Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := (fam_compact S hS hT pS xt ν τ).exists_isMinOn hne
      (continuous_apply pS).continuousOn
    have hpos : 0 < y₀ pS := lt_of_le_of_ne ((limSupport_sub S hS hT hy₀.1).1 pS)
      (Ne.symm (fam_disjoint S hS hT pS xt htr τ hν y₀ hy₀))
    refine ⟨min (τ / 2) (y₀ pS / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), fun y hy => ?_⟩
    have := isMinOn_iff.mp hmin y hy
    have := min_le_right (τ / 2) (y₀ pS / 2)
    linarith
  · exact ⟨τ / 2, by linarith, by linarith, fun y hy => absurd ⟨y, hy⟩ hne⟩

include hS hT htr in
/-- **The recursive choices of Lemma `thinfam` exist** (with `ν_j = κ_j = τ_j/(4m)`). -/
theorem famChoice_exists {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (N : ℕ) :
    ∃ τ ν κ : ℕ → ℝ, FamChoice S T pS xt c N τ ν κ := by
  have hm : (0 : ℝ) < 4 * ((g : ℝ) + 1) := by positivity
  have step : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ τ', 0 < τ' ∧ τ' < τ ∧
      ∀ y ∈ limSupport S T \ regions S pS xt (τ / (4 * ((g : ℝ) + 1))) τ, τ' < y pS := by
    intro τ hτ _
    exact choice_exists S hS hT pS xt htr (div_pos hτ hm) hτ
  classical
  let f : ℝ → ℝ := fun τ => if h : 0 < τ ∧ τ ≤ 1 then Classical.choose (step τ h.1 h.2) else τ
  let τs : ℕ → ℝ := fun j => Nat.rec (c / 2) (fun _ t => f t) j
  have hτs0 : τs 0 = c / 2 := rfl
  have hτsS : ∀ j, τs (j + 1) = f (τs j) := fun j => rfl
  have pos : ∀ j, 0 < τs j ∧ τs j ≤ 1 := by
    intro j
    induction j with
    | zero => rw [hτs0]; constructor <;> linarith
    | succ j ih =>
      rw [hτsS]
      have hf : f (τs j) = Classical.choose (step (τs j) ih.1 ih.2) := dite_eq_left ih
      rw [hf]
      have := Classical.choose_spec (step (τs j) ih.1 ih.2)
      exact ⟨this.1, this.2.1.le.trans ih.2⟩
  refine ⟨τs, fun j => τs j / (4 * ((g : ℝ) + 1)), fun j => τs j / (4 * ((g : ℝ) + 1)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (pos 0).1
  · rw [hτs0]; linarith
  · exact fun j _ => div_pos (pos j).1 hm
  · exact fun j _ => le_rfl
  · exact fun j _ => div_pos (pos j).1 hm
  · exact fun j _ => le_rfl
  · exact fun j _ => (pos (j + 1)).1
  · intro j _
    rw [hτsS]
    have hf : f (τs j) = Classical.choose (step (τs j) (pos j).1 (pos j).2) := dite_eq_left (pos j)
    rw [hf]
    exact (Classical.choose_spec (step (τs j) (pos j).1 (pos j).2)).2.1
  · intro j _ y hy
    rw [hτsS]
    have hf : f (τs j) = Classical.choose (step (τs j) (pos j).1 (pos j).2) := dite_eq_left (pos j)
    rw [hf]
    exact (Classical.choose_spec (step (τs j) (pos j).1 (pos j).2)).2.2 y hy

/-! ### Part (i) -/

theorem beta_trace {ν τ κ : ℝ} (l : Fin g) (hl : xt l ∈ simplex S) :
    beta S pS xt ν τ κ (Fin.castSucc l) = (1 - κ) * (1 - ν) := by
  unfold beta bprime
  rw [anchor_trace]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hl.2]
  ring

theorem beta_last {ν τ κ : ℝ} : beta S pS xt ν τ κ (Fin.last g) = (1 - κ) * τ := by
  unfold beta bprime
  rw [anchor_last]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ep_sum]
  ring

/-- **Lemma `thinfam`(i)**, for one family with `0 < ν, κ ≤ τ/(4m)` and `0 < τ ≤ 1`:
the margin `Δ = 1 − Σ_i (1 − β_i)` is at least `τ/2`, `β_m ≥ τ/2`, `β_i ≥ Δ` for all `i`,
and `β_l ≥ 1 − ν − κ` for `l ≤ g`. -/
theorem fam_i_one (hxt : ∀ l, xt l ∈ simplex S) {ν τ κ : ℝ} (hν : 0 < ν)
    (hνle : ν ≤ τ / (4 * ((g : ℝ) + 1))) (hκ : 0 < κ) (hκle : κ ≤ τ / (4 * ((g : ℝ) + 1)))
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    τ / 2 ≤ 1 - ∑ i, (1 - beta S pS xt ν τ κ i) ∧ τ / 2 ≤ beta S pS xt ν τ κ (Fin.last g) ∧
      (∀ i, 1 - ∑ i', (1 - beta S pS xt ν τ κ i') ≤ beta S pS xt ν τ κ i) ∧
      ∀ l : Fin g, 1 - ν - κ ≤ beta S pS xt ν τ κ (Fin.castSucc l) := by
  have hm : (0 : ℝ) < 4 * ((g : ℝ) + 1) := by positivity
  set u := τ / (4 * ((g : ℝ) + 1)) with hu
  have hu4 : 4 * ((g : ℝ) + 1) * u = τ := by rw [hu]; field_simp
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have htot : ∑ i, (1 - beta S pS xt ν τ κ i) =
      g * (1 - (1 - κ) * (1 - ν)) + (1 - (1 - κ) * τ) := by
    rw [Fin.sum_univ_castSucc]
    have e1 : ∀ l : Fin g, beta S pS xt ν τ κ (Fin.castSucc l) = (1 - κ) * (1 - ν) :=
      fun l => beta_trace S pS xt l (hxt l)
    simp only [e1, beta_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hκτ : κ * τ ≤ κ := mul_le_of_le_one_right hκ.le hτ1
  have hgκν : 0 ≤ g * κ * ν := by positivity
  have h1 : g * κ ≤ g * u := mul_le_mul_of_nonneg_left hκle hg
  have h2 : g * ν ≤ g * u := mul_le_mul_of_nonneg_left hνle hg
  have hΔ : τ / 2 ≤ 1 - ∑ i, (1 - beta S pS xt ν τ κ i) := by
    rw [htot]
    nlinarith
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · rw [beta_last]
    have : κ ≤ 1 / 2 := by
      have : u ≤ τ / 4 := by
        rw [hu]
        exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith)
      linarith
    nlinarith
  · intro i
    have hsingle : 1 - beta S pS xt ν τ κ i ≤ ∑ i', (1 - beta S pS xt ν τ κ i') := by
      refine Finset.single_le_sum (f := fun i' => 1 - beta S pS xt ν τ κ i') (fun i' _ => ?_)
        (Finset.mem_univ i)
      rcases Fin.eq_castSucc_or_eq_last i' with ⟨l, rfl⟩ | rfl
      · rw [beta_trace S pS xt l (hxt l)]
        have : ν ≤ 1 := by
          have : u ≤ τ / 4 := by
            rw [hu]
            exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith)
          linarith
        have : κ ≤ 1 := by
          have : u ≤ τ / 4 := by
            rw [hu]
            exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith)
          linarith
        nlinarith
      · rw [beta_last]; nlinarith
    linarith
  · intro l
    rw [beta_trace S pS xt l (hxt l)]
    nlinarith

/-! ### Part (ii) -/

theorem FamChoice.tau_pos {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) : ∀ j ≤ N, 0 < τ j := by
  intro j hj
  cases j with
  | zero => exact hF.τ0
  | succ j => exact hF.succ_pos j (by omega)

theorem FamChoice.tau_anti {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) : ∀ a b, a ≤ b → b ≤ N → τ b ≤ τ a := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · have := hF.succ_lt b (by omega)
      have := ih (by omega) (by omega)
      linarith

theorem FamChoice.tau_le_c {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j ≤ N) : τ j < c :=
  (hF.tau_anti S pS xt 0 j (Nat.zero_le _) hj).trans_lt hF.τc

theorem FamChoice.nu_le_one {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) : ν j ≤ 1 := by
  have h1 := hF.ν_le j hj
  have h2 := hF.tau_le_c S pS xt hj.le
  have h3 := hF.tau_pos S pS xt j hj.le
  have hm : (1 : ℝ) ≤ 4 * ((g : ℝ) + 1) := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    linarith
  have : τ j / (4 * ((g : ℝ) + 1)) ≤ τ j := div_le_self h3.le hm
  linarith

theorem FamChoice.kappa_le_one {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) : κ j ≤ 1 / 2 := by
  have h1 := hF.κ_le j hj
  have h2 := hF.tau_le_c S pS xt hj.le
  have h3 := hF.tau_pos S pS xt j hj.le
  have hm : (1 : ℝ) ≤ 4 * ((g : ℝ) + 1) := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    linarith
  have : τ j / (4 * ((g : ℝ) + 1)) ≤ τ j := div_le_self h3.le hm
  linarith

include hS hT htr in
/-- **Lemma `thinfam`(i)** for the families `j < N`. -/
theorem fam_i {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) :
    τ j / 2 ≤ 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i) ∧
      τ j / 2 ≤ beta S pS xt (ν j) (τ j) (κ j) (Fin.last g) ∧
      (∀ i, 1 - ∑ i', (1 - beta S pS xt (ν j) (τ j) (κ j) i') ≤
        beta S pS xt (ν j) (τ j) (κ j) i) ∧
      ∀ l : Fin g, 1 - ν j - κ j ≤ beta S pS xt (ν j) (τ j) (κ j) (Fin.castSucc l) :=
  fam_i_one S pS xt (fun l => limSupport_sub S hS hT (xt_mem S pS xt htr l).1)
    (hF.ν_pos j hj) (hF.ν_le j hj) (hF.κ_pos j hj) (hF.κ_le j hj)
    (hF.tau_pos S pS xt j hj.le)
    (by linarith [hF.tau_le_c S pS xt hj.le])

include hS hT in
/-- **Lemma `thinfam`(ii)**, first assertion: a point of `Λ` lies outside at most one `O_j`. -/
theorem fam_ii {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {y : S → ℝ} (hy : y ∈ limSupport S T) {j j' : ℕ}
    (hj : j < N) (hj' : j' < N) (h : y ∉ regions S pS xt (ν j) (τ j))
    (h' : y ∉ regions S pS xt (ν j') (τ j')) : j = j' := by
  have hyΔ := limSupport_sub S hS hT hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hF.succ_min j hj y ⟨hy, h⟩
    have h2 := not_mem_regions S pS xt _ _ hyΔ h'
    have h3 := hF.tau_anti S pS xt (j + 1) j' (by omega) hj'.le
    linarith
  · have h1 := hF.succ_min j' hj' y ⟨hy, h'⟩
    have h2 := not_mem_regions S pS xt _ _ hyΔ h
    have h3 := hF.tau_anti S pS xt (j' + 1) j (by omega) hj.le
    linarith

include hS hT htr in
/-- **Lemma `thinfam`(ii)**, second assertion: points of `Λ` with `x_p = 0` or `x_p ≥ c`
lie in every `O_j`. -/
theorem fam_ii_all {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (hF : FamChoice S T pS xt c N τ ν κ) {y : S → ℝ} (hy : y ∈ limSupport S T)
    (hp : y pS = 0 ∨ c ≤ y pS) {j : ℕ} (hj : j < N) : y ∈ regions S pS xt (ν j) (τ j) := by
  rcases hp with hp | hp
  · have : y ∈ Set.range xt := by
      rw [← htr]
      exact ⟨hy, hp⟩
    obtain ⟨l, rfl⟩ := this
    exact mem_regions_trace S pS xt _ (hF.ν_pos j hj) l (limSupport_sub S hS hT hy)
  · exact mem_regions_big S pS xt _ (limSupport_sub S hS hT hy)
      ((hF.tau_le_c S pS xt hj.le).trans_le hp)

/-! ### `D(b)` -/

include hS in
/-- `D(b) ≤ H^{‖b‖₁}` for `b ≥ 0`, `H ≥ 1`, `M = log H`. -/
theorem D_le {b : S → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ) {H : ℝ} (hH : 1 ≤ H) :
    (Dfun S b (Real.log H) : ℝ) ≤ H ^ (∑ ℓ, b ℓ) := by
  have hH0 : 0 < H := by linarith
  have hM : 0 ≤ Real.log H := Real.log_nonneg hH
  unfold Dfun
  rw [Real.rpow_sum_of_pos hH0]
  push_cast
  refine Finset.prod_le_prod₀ (fun ℓ _ => by positivity) fun ℓ _ => ?_
  have hl := prime_pos hS ℓ
  have hℓ0 : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast (hS ℓ ℓ.2).pos
  have hfl : (⌊b ℓ * Real.log H / Real.log ((ℓ : ℕ) : ℝ)⌋₊ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) ≤
      b ℓ * Real.log H := by
    have := Nat.floor_le (div_nonneg (mul_nonneg (hb ℓ) hM) hl.le)
    rwa [le_div_iff₀ hl] at this
  generalize ⌊b ℓ * Real.log H / Real.log ((ℓ : ℕ) : ℝ)⌋₊ = n at hfl ⊢
  have e : ((ℓ : ℕ) : ℝ) ^ n = Real.exp (n * Real.log ((ℓ : ℕ) : ℝ)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hℓ0 _)]
  rw [e, Real.rpow_def_of_pos hH0]
  exact Real.exp_le_exp.mpr (by linarith)

include hS in
/-- `H^{‖b‖₁}/c_S ≤ D(b)` for `H > 0`, `M = log H`, `c_S = ∏_{ℓ ∈ S} ℓ`. -/
theorem le_D (b : S → ℝ) {H : ℝ} (hH : 0 < H) :
    H ^ (∑ ℓ, b ℓ) / ∏ ℓ : S, ((ℓ : ℕ) : ℝ) ≤ (Dfun S b (Real.log H) : ℝ) := by
  unfold Dfun
  rw [Real.rpow_sum_of_pos hH, ← Finset.prod_div_distrib]
  push_cast
  refine Finset.prod_le_prod₀ (fun ℓ _ => div_nonneg (Real.rpow_nonneg hH.le _)
    (Nat.cast_nonneg _)) fun ℓ _ => ?_
  have hl := prime_pos hS ℓ
  have hℓ0 : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast (hS ℓ ℓ.2).pos
  have hfl : b ℓ * Real.log H - Real.log ((ℓ : ℕ) : ℝ) ≤
      (⌊b ℓ * Real.log H / Real.log ((ℓ : ℕ) : ℝ)⌋₊ : ℝ) * Real.log ((ℓ : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (b ℓ * Real.log H / Real.log ((ℓ : ℕ) : ℝ))
    rw [div_lt_iff₀ hl] at h1
    linarith
  generalize ⌊b ℓ * Real.log H / Real.log ((ℓ : ℕ) : ℝ)⌋₊ = n at hfl ⊢
  have e : ((ℓ : ℕ) : ℝ) ^ n = Real.exp (n * Real.log ((ℓ : ℕ) : ℝ)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hℓ0 _)]
  rw [div_le_iff₀ hℓ0, Real.rpow_def_of_pos hH, e]
  calc Real.exp (Real.log H * b ℓ) ≤ Real.exp (n * Real.log ((ℓ : ℕ) : ℝ) + Real.log ((ℓ : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (n * Real.log ((ℓ : ℕ) : ℝ)) * ((ℓ : ℕ) : ℝ) := by
        rw [Real.exp_add, Real.exp_log hℓ0]

include hS in
/-- The divisibility step of (iii): if `b_ℓ M ≤ ν_ℓ(s) log ℓ` for every `ℓ`, then `D(b) ∣ s`. -/
theorem dvd_of_le {b : S → ℝ} {M : ℝ} {s : ℕ} (hs : s ≠ 0) (hsS : s.primeFactors ⊆ S)
    (h : ∀ ℓ : S, b ℓ * M ≤ (s.factorization ℓ : ℝ) * Real.log ((ℓ : ℕ) : ℝ)) :
    Dfun S b M ∣ s := by
  conv_rhs => rw [prod_eq S hs hsS]
  unfold Dfun
  refine Finset.prod_dvd_prod_of_dvd _ _ fun ℓ _ => pow_dvd_pow _ ?_
  refine Nat.floor_le_of_le ?_
  rw [div_le_iff₀ (prime_pos hS ℓ)]
  exact h ℓ

end

end CandidateI.Thin.Fam
