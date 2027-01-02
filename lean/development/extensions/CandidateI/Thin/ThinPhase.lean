import CandidateI.Thin.FamDiv
import CandidateI.Thin.PhasePack
import CandidateI.Thin.NoRelations

/-!
# Lemmas `thinfam`, `thinphase`, `thinpack` (and `thinnr`) assembled at the printed scales

Article I, Sections `thinplan`, `thinfamsec`, `thinphasesec`, `thinpacksec` (`papers/I/thin.tex`).

With the objects of `CandidateI.Thin.Families` (`S`, `𝒮 = T`, `Λ`, the trace points `xt`, the
families of `FamChoice`), the printed witnesses and the sets `𝒩`, `𝒩^cl` are:
* a witness of `n > 0` is `s ∈ 𝒮` with `s ≥ B` and `s ∣ n` (`Witness`);
* `𝒩` is the set of `n ≤ 2JH` with a witness (`wit`); `n` is clean if it has a witness `s` with
  `p^{ν_p(s)} ≤ q` or `ν_p(s) log p ≥ cM` (`clean`).

`phases_packets_fam`: for all large `H` at which every family `D_{j,i} = D(b'_{j,i})`
satisfies (NR), there is `ℰ ⊂ [0, H] ∩ ℤ` with `|ℰ| ≥ c₀H/G` and the packet properties of
Lemma `thinpack` for `𝒯_L` (sums of members of `𝒩`) and `𝒯_L^cl` (sums of clean members).
This is the printed chain thinfam(i),(iii) → thinphase → thinpack; the exceptional sets `E(n)`
are constructed here (`|E(n)| ≤ 1` and `E(n) = ∅` for clean `n` come from `fam_iii`), so no
hypothesis on them remains. (NR) is a hypothesis, as in the printed Lemma `thinphase`.

`phases_packets_ev` (CONDITIONAL on `MinimalSumsHypothesis S`, Lemma `ev`): with
`σ ≤ Δ_j²/(100(m+1))` for every family, Lemma `thinnr` (`no_relations`) gives (NR) for all large
`H`, and the conclusion holds for all large `H` without (NR) as a hypothesis (the route of (b)).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology Real

noncomputable section

variable (S : Finset ℕ)

/-- `s` is a witness of `n`: `s ∈ 𝒮`, `s ≥ B`, `s ∣ n`. -/
def Witness (T : Set ℕ) (H : ℝ) (n s : ℕ) : Prop := s ∈ T ∧ Bscale S H ≤ s ∧ s ∣ n

/-- `𝒩`: the positive `n ≤ 2JH` having a witness. -/
def wit (T : Set ℕ) (J H : ℝ) : Set ℕ :=
  {n | 0 < n ∧ (n : ℝ) ≤ 2 * J * H ∧ ∃ s, Witness S T H n s}

/-- The clean members of `𝒩`: some witness has `p^{ν_p(s)} ≤ q` or `ν_p(s) log p ≥ cM`. -/
def clean (T : Set ℕ) (pS : S) (q : ℕ) (c J H : ℝ) : Set ℕ :=
  {n | 0 < n ∧ (n : ℝ) ≤ 2 * J * H ∧ ∃ s, Witness S T H n s ∧
    ((pS : ℕ) ^ s.factorization pS ≤ q ∨
      c * Real.log H ≤ (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ))}

theorem anchor_nonneg (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (hxt : ∀ l, xt l ∈ simplex S)
    {ν τ : ℝ} (hν : ν ≤ 1) (hτ : 0 ≤ τ) (i : Fin (g + 1)) (ℓ : S) :
    0 ≤ anchor S pS xt ν τ i ℓ := by
  unfold anchor
  split_ifs with h
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) ((hxt _).1 ℓ)
  · simp only [Pi.smul_apply, smul_eq_mul, ep]
    split_ifs <;> simp [hτ]

theorem bprime_nonneg (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (hxt : ∀ l, xt l ∈ simplex S)
    {ν τ κ : ℝ} (hν : ν ≤ 1) (hτ : 0 ≤ τ) (hκ : κ ≤ 1) (i : Fin (g + 1)) (ℓ : S) :
    0 ≤ bprime S pS xt ν τ κ i ℓ := by
  simp only [bprime, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by linarith) (anchor_nonneg S pS xt hxt hν hτ i ℓ)

theorem beta_le_one (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (hxt : ∀ l, xt l ∈ simplex S)
    {ν τ κ : ℝ} (hν0 : 0 ≤ ν) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1) (i : Fin (g + 1)) : beta S pS xt ν τ κ i ≤ 1 := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
  · rw [beta_trace S pS xt l (hxt l)]
    nlinarith
  · rw [beta_last]
    nlinarith

theorem Dfun_pos (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : S → ℝ) (M : ℝ) : 0 < Dfun S b M :=
  Finset.prod_pos fun ℓ _ => pow_pos (hS ℓ ℓ.2).pos _

theorem cS_pos (hS : ∀ ℓ ∈ S, ℓ.Prime) : (0 : ℝ) < ∏ ℓ : S, ((ℓ : ℕ) : ℝ) :=
  Finset.prod_pos fun ℓ _ => by exact_mod_cast (hS ℓ ℓ.2).pos

theorem one_le_cS (hS : ∀ ℓ ∈ S, ℓ.Prime) : (1 : ℝ) ≤ ∏ ℓ : S, ((ℓ : ℕ) : ℝ) :=
  Finset.one_le_prod₀ fun ℓ _ => by exact_mod_cast (hS ℓ ℓ.2).one_lt.le

/-! ### `b(D(b)) = 1` (needed by Lemma `thinnr`) -/

theorem bS_one (T' : Finset ℕ) : bS T' 1 = 1 := by
  simp [bS]

theorem bS_prime (hS : ∀ ℓ ∈ S, ℓ.Prime) {ℓ : ℕ} (hℓ : ℓ ∈ S) : bS S (ℓ : ℤ) = 1 := by
  unfold bS
  have := Fact.mk (hS ℓ hℓ)
  rw [← Finset.mul_prod_erase S _ hℓ]
  have h1 : ∏ p ∈ S.erase ℓ, padicNorm p ((ℓ : ℤ) : ℚ) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have := Fact.mk (hS p (Finset.mem_of_mem_erase hp))
    rw [Int.cast_natCast]
    exact padicNorm.padicNorm_of_prime_of_ne (Finset.ne_of_mem_erase hp)
  rw [h1, Int.cast_natCast, padicNorm.padicNorm_p_of_prime, mul_one]
  have : (0 : ℚ) < ℓ := by exact_mod_cast (hS ℓ hℓ).pos
  rw [abs_of_pos this, mul_inv_cancel₀ this.ne']

theorem bS_pow (hS : ∀ ℓ ∈ S, ℓ.Prime) (x : ℤ) (k : ℕ) : bS S (x ^ k) = bS S x ^ k := by
  induction k with
  | zero => simp [bS_one]
  | succ k ih => rw [pow_succ, bS_mul S hS, ih, pow_succ]

theorem bS_Dfun (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : S → ℝ) (M : ℝ) : bS S (Dfun S b M : ℤ) = 1 := by
  unfold Dfun
  push_cast
  have key : ∀ U : Finset S,
      bS S (∏ ℓ ∈ U, ((ℓ : ℕ) : ℤ) ^ ⌊b ℓ * M / Real.log ((ℓ : ℕ) : ℝ)⌋₊) = 1 := by
    intro U
    classical
    induction U using Finset.induction_on with
    | empty => simp [bS_one]
    | insert a U ha ih =>
      rw [Finset.prod_insert ha, bS_mul S hS, ih, bS_pow S hS, bS_prime S hS a.2]
      simp
  exact key Finset.univ

/-! ### The assembled statement -/

variable (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT htr in
/-- **Lemmas `thinfam`, `thinphase` and `thinpack` at the printed scales.** For all large `H`:
if every family `D_{j,i} = D(b'_{j,i})` (`j < N`, `i ≤ m`) satisfies (NR) at `H`, there is
`ℰ ⊂ [0, H] ∩ ℤ` with `|ℰ| ≥ c₀H/G`, `G = ⌊(log H)²⌋`, such that for `j, j' ∈ ℰ` and `n, n'`
sums of at most `L` members of `𝒩`, `|(j+n) − (j'+n')| ≤ G` implies
`|(j+n) − (j'+n')| < ηG/50`, `q ∣ n − n'`, and `j + n = j' + n'` when `n, n'` are sums of clean
members. -/
theorem phases_packets_fam {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} (hN : 0 < N)
    {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ) {q : ℕ} (hq : 0 < q) {J : ℝ}
    (hJ : 0 < J) {σ η : ℝ} {L : ℕ} (hσ : 0 < σ) (hη : 0 < η) (hη' : η < 1 / 10)
    (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N) :
    ∀ᶠ H : ℝ in atTop,
      (∀ j : Fin N, NRAt σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i)
        (Real.log H))) →
      ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
        ∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (wit S T J H) L, ∀ n' ∈ Sums (wit S T J H) L,
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
            (q : ℤ) ∣ (n : ℤ) - n' ∧
            (n ∈ Sums (clean S T pS q c J H) L → n' ∈ Sums (clean S T pS q c J H) L →
              j + n = j' + n') := by
  classical
  have hxt : ∀ l, xt l ∈ simplex S := fun l =>
    limSupport_sub S hS hT (xt_mem S pS xt htr l).1
  filter_upwards [phases_packets (m := g + 1) (J := J) hσ hN hq hη hη' hNL (cS_pos S hS),
    fam_iii S hS hT pS xt htr hc hF q hJ, eventually_ge_atTop 1] with H hPP hiii hH1
  intro hNR
  have hH0 : 0 < H := by linarith
  let D : Fin N → Fin (g + 1) → ℕ := fun j i =>
    Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)
  let β : Fin N → Fin (g + 1) → ℝ := fun j i => beta S pS xt (ν j) (τ j) (κ j) i
  let E : ℕ → Finset (Fin N) := fun n =>
    if n ∈ wit S T J H then Finset.univ.filter (fun j => ¬ ∃ i, D j i ∣ n) else ∅
  have hν1 : ∀ j : Fin N, ν j ≤ 1 := fun j => hF.nu_le_one S pS xt hc j.isLt
  have hκ1 : ∀ j : Fin N, κ j ≤ 1 / 2 := fun j => hF.kappa_le_one S pS xt hc j.isLt
  have hτ1 : ∀ j : Fin N, τ j < c := fun j => hF.tau_le_c S pS xt j.isLt.le
  have hτ0 : ∀ j : Fin N, 0 < τ j := fun j => hF.tau_pos S pS xt j j.isLt.le
  refine hPP D β (fun j i => beta_le_one S pS xt hxt (hF.ν_pos j j.isLt).le
      (hτ0 j).le (by linarith [hτ1 j]) (hF.κ_pos j j.isLt).le (by linarith [hκ1 j]) i)
    (fun j => ?_) (fun j i => Dfun_pos S hS _ _) (fun j i => le_D S hS (bprime S pS xt (ν j) (τ j) (κ j) i) hH0)
    (fun j i => D_le S hS (b := bprime S pS xt (ν j) (τ j) (κ j) i)
      (bprime_nonneg S pS xt hxt (hν1 j) (hτ0 j).le (by linarith [hκ1 j]) i) hH1)
    hNR (wit S T J H) (clean S T pS q c J H) (fun n ⟨h0, h1, s, hw, _⟩ => ⟨h0, h1, s, hw⟩) (fun n hn => hn.2.1) E (fun n => ?_) (fun n hn => ?_)
    (fun n hn j hj => ?_)
  · show ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i) ≤ 1
    have := (fam_i S hS hT pS xt htr hc hF j.isLt).1
    linarith [hτ0 j]
  · by_cases hn : n ∈ wit S T J H
    · obtain ⟨hn0, hnJ, s, hsT, hBs, hsn⟩ := hn
      have hsle : (s : ℝ) ≤ 2 * J * H :=
        le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hsn) hnJ
      have h1 := (hiii s hsT hBs hsle).1
      have hE : E n = Finset.univ.filter (fun j => ¬ ∃ i, D j i ∣ n) :=
        ite_eq_left ⟨hn0, hnJ, s, hsT, hBs, hsn⟩
      rw [hE]
      refine le_trans (Finset.card_le_card_of_injOn (fun j : Fin N => (j : ℕ)) ?_
        Fin.val_injective.injOn) h1
      intro j hj
      rw [Finset.coe_filter] at hj
      rw [Finset.coe_filter]
      refine ⟨Finset.mem_range.mpr j.isLt, fun ⟨i, hi⟩ => hj.2 ⟨i, hi.trans hsn⟩⟩
    · have hE : E n = ∅ := ite_eq_right hn
      rw [hE]
      simp
  · obtain ⟨hn0, hnJ, s, ⟨hsT, hBs, hsn⟩, hcl⟩ := hn
    have hsle : (s : ℝ) ≤ 2 * J * H :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hsn) hnJ
    have h2 := (hiii s hsT hBs hsle).2 hcl
    have hE : E n = Finset.univ.filter (fun j => ¬ ∃ i, D j i ∣ n) :=
      ite_eq_left ⟨hn0, hnJ, s, hsT, hBs, hsn⟩
    rw [hE, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨i, hi⟩ := h2 j j.isLt
    exact hj ⟨i, hi.trans hsn⟩
  · have hE : E n = Finset.univ.filter (fun j => ¬ ∃ i, D j i ∣ n) := ite_eq_left hn
    rw [hE, Finset.mem_filter, not_and, not_not] at hj
    exact hj (Finset.mem_univ j)

include hS hT htr in
/-- **The route of Theorem `thin`(b)**, CONDITIONAL on `MinimalSumsHypothesis S` (Lemma `ev`):
if `σ ≤ Δ_j²/(100(m+1))` for every family (`Δ_j = 1 − Σ_i (1 − β_{j,i})`, `m = g + 1`), then
for all large `H` the conclusion of `phases_packets_fam` holds, (NR) being supplied by
`no_relations` (Lemma `thinnr`). -/
theorem phases_packets_ev (hev : MinimalSumsHypothesis S) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    (hN : 0 < N) {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ) {q : ℕ} (hq : 0 < q)
    {J : ℝ} (hJ : 0 < J) {σ η : ℝ} {L : ℕ} (hσ : 0 < σ)
    (hσΔ : ∀ j < N, σ ≤ (1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)) ^ 2 /
      (100 * (((g + 1 : ℕ) : ℝ) + 1)))
    (hη : 0 < η) (hη' : η < 1 / 10) (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N) :
    ∀ᶠ H : ℝ in atTop,
      ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
        ∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (wit S T J H) L, ∀ n' ∈ Sums (wit S T J H) L,
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
            (q : ℤ) ∣ (n : ℤ) - n' ∧
            (n ∈ Sums (clean S T pS q c J H) L → n' ∈ Sums (clean S T pS q c J H) L →
              j + n = j' + n') := by
  have hxt : ∀ l, xt l ∈ simplex S := fun l =>
    limSupport_sub S hS hT (xt_mem S pS xt htr l).1
  have hNR : ∀ᶠ H : ℝ in atTop, ∀ j : Fin N, NRAt σ H (fun i =>
      Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) := by
    rw [Filter.eventually_all]
    intro j
    have hi := fam_i S hS hT pS xt htr hc hF j.isLt
    have hτ0 := hF.tau_pos S pS xt j j.isLt.le
    have hτ1 := hF.tau_le_c S pS xt j.isLt.le
    have hκ1 := hF.kappa_le_one S pS xt hc j.isLt
    exact no_relations S hS hev (m := g + 1) (by linarith [hi.1]) hσ (hσΔ j j.isLt)
      (one_le_cS S hS) _ hi.2.2.1
      (fun i => beta_le_one S pS xt hxt (hF.ν_pos j j.isLt).le hτ0.le (by linarith)
        (hF.κ_pos j j.isLt).le (by linarith) i)
      (by ring) (fun H i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H))
      (fun H hH i => le_D S hS _ (by linarith)) (fun H i => Dfun_pos S hS _ _)
      (fun H i => bS_Dfun S hS _ _)
  filter_upwards [phases_packets_fam S hS hT pS xt htr hc hN hF hq hJ hσ hη hη' hNL, hNR]
    with H h1 h2
  exact h1 h2

end

end CandidateI.Thin.Fam
