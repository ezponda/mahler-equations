import CandidateI.Thin.ThinPhase
import CandidateI.Thin.Timing
import CandidateI.Scales

/-!
# Theorem `thin` of Article I: the scales of (b) and of (c)

Article I, `papers/I/thin.tex`: "Proof of Theorem `thin`(a) and (b)" (the choice of `σ` and the
use of Lemma `thinnr`) and Section `thinnest`, "Proof of Theorem `thin`(c)" (the additional
choices in the families and the selected scale).

With `S`, `𝒮 = T`, the trace points `xt` (`m = g + 1`) and the families of `FamChoice`:

* `scales_b` (uses Lemma `ev`, `MinimalSumsHypothesis S`): there are families and `σ > 0` such
  that every large `H` satisfies (NR) for every family.
* `scales_c` (no Lemma `ev`): for `0 < ε ≤ 1` there are families, `σ > 0` and `M₁` such that for
  every `M₀ ≥ M₁` some integer `H ≥ e^{M₀}` with `log H ≤ (1 + ε) M₀` satisfies (NR) for every
  family. This is the printed selection of `M_1, …, M_N` with `H = ⌈e^{M_N}⌉`.

`timing_all` is Lemma `thintiming`(i) for every `m ≥ 1`, with the printed `γ`.
-/

set_option autoImplicit false
open Real Filter

namespace CandidateI.Thin.Final
noncomputable section

/-! ### Lemma `thintiming` for all `m = n + 1` -/

/-- The printed `γ`: `τ/2` for `m = 1` and `ℓ₀ ϑ^{m-2}/(64 m)` for `m ≥ 2`. -/
def gamm (n : ℕ) (τ ω : ℝ) : ℝ := if n = 0 then τ / 2 else Scales.gam (n + 1) τ ω

theorem gamm_pos (n : ℕ) {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 < ω) : 0 < gamm n τ ω := by
  unfold gamm
  split_ifs
  · linarith
  · unfold Scales.gam Scales.ell Scales.theta
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : 0 < min (ω / 2) (min (τ / (8 * ((n + 1 : ℕ) : ℝ))) (1 / 4)) :=
      lt_min (by linarith) (lt_min (by positivity) (by norm_num))
    positivity

theorem gamm_le_one (n : ℕ) {τ ω : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hω : 0 < ω) :
    gamm n τ ω ≤ 1 := by
  unfold gamm
  split_ifs
  · linarith
  · unfold Scales.gam Scales.ell Scales.theta
    have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have h0 : 0 < min (ω / 2) (min (τ / (8 * m)) (1 / 4)) :=
      lt_min (by linarith) (lt_min (by positivity) (by norm_num))
    have h1 : min (ω / 2) (min (τ / (8 * m)) (1 / 4)) ≤ 1 / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (1 / (8 * m)) ^ (n + 1 - 2) ≤ 1 :=
      pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    have h3 : (0 : ℝ) ≤ (1 / (8 * m)) ^ (n + 1 - 2) := by positivity
    rw [div_le_one (by positivity)]
    nlinarith

/-- **Lemma `thintiming`(i)** for every `m = n + 1 ≥ 1`. -/
theorem timing_all (n : ℕ) {τ ω C₀ : ℝ} (hτ : 0 < τ) (hω : 0 < ω)
    (D : Fin (n + 1) → ℝ → ℕ) (β : Fin (n + 1) → ℝ) (pos : ∀ i t, 1 ≤ t → 0 < D i t)
    (nest : ∀ i t t', t ≤ t' → D i t ∣ D i t')
    (hlog : ∀ i t, 1 ≤ t → |log (D i t) - β i * t| ≤ C₀)
    (hβ : ∀ i, i ≠ Fin.last n → 1 - gamm n τ ω ≤ β i) (hβm : τ ≤ β (Fin.last n)) :
    ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → ∃ t : ℤ, T ≤ t ∧ (t : ℝ) ≤ (1 + ω) * T ∧
      ∀ x, ¬ Nested.BadRow D (gamm n τ ω) t x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨max 1 (max (2 * C₀ / τ + 1) (1 / ω)), fun T hT => ⟨⌈T⌉, ?_⟩⟩
    have h1 := (le_max_left _ _).trans hT
    have h2 := (le_max_right _ _).trans hT
    have := Nested.one (D := D) (C₀ := C₀) hτ hω (fun t ht => pos 0 t ht) (fun t ht => by
      have h := (abs_le.mp (hlog 0 t ht)).1
      have hb : τ ≤ β 0 := hβm
      nlinarith) h1 ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2)
    simpa [gamm] using this
  · have hγ : gamm n τ ω = Scales.gam (n + 1) τ ω := by simp [gamm, hn.ne']
    refine ⟨Scales.threshold (n + 1) τ ω C₀, fun T hT => ?_⟩
    rw [hγ] at hβ ⊢
    exact Scales.timing n hn hτ hω D β pos (fun i t t' _ h => nest i t t' h) hlog hβ hβm hT

/-- A bad row for a parameter is a bad row for every larger parameter. -/
theorem badRow_mono {m : ℕ} {D : Fin m → ℝ → ℕ} {γ γ' t : ℝ} (h : γ ≤ γ') (ht : 0 ≤ t)
    {x : Fin m → ℤ} (b : Nested.BadRow D γ t x) : Nested.BadRow D γ' t x := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  refine ⟨b1, fun i => (b2 i).trans (exp_le_exp.mpr ?_), b3, b4.trans (exp_le_exp.mpr ?_)⟩
  · nlinarith
  · nlinarith

/-! ### The families -/

variable (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Fam.Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : Fam.limSupport S T ∩ {y | y pS = 0} = Set.range xt)

/-- The divisors `D_{j,i}(M) = D(b'_{j,i})` of a family, as functions of the time `M`. -/
def famD (ν τ κ : ℝ) (i : Fin (g + 1)) (M : ℝ) : ℕ := Fam.Dfun S (Fam.bprime S pS xt ν τ κ i) M

include hS in
theorem Dfun_nest {b : S → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ) {M M' : ℝ} (h : M ≤ M') :
    Fam.Dfun S b M ∣ Fam.Dfun S b M' := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun ℓ _ => pow_dvd_pow _ (Nat.floor_mono ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (hb ℓ)) (Fam.prime_pos hS ℓ).le

include hS in
/-- `|log D(b)(M) − ‖b‖₁ M| ≤ log c_S` for `M ≥ 0`. -/
theorem Dfun_log {b : S → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ) {M : ℝ} (hM : 0 ≤ M) :
    |log (Fam.Dfun S b M) - (∑ ℓ, b ℓ) * M| ≤ log (∏ ℓ : S, ((ℓ : ℕ) : ℝ)) := by
  have hc := Fam.cS_pos S hS
  have hD : (0 : ℝ) < Fam.Dfun S b M := by exact_mod_cast Fam.Dfun_pos S hS b M
  have h1 := Fam.D_le S hS hb (H := exp M) (one_le_exp hM)
  have h2 := Fam.le_D S hS b (H := exp M) (exp_pos M)
  rw [log_exp] at h1 h2
  rw [← exp_mul] at h1 h2
  have l1 := log_le_log hD h1
  have l2 := log_le_log (div_pos (exp_pos _) hc) h2
  rw [log_exp] at l1
  rw [log_div (exp_pos _).ne' hc.ne', log_exp] at l2
  have l0 := log_nonneg (Fam.one_le_cS S hS)
  rw [abs_le]
  constructor <;> nlinarith

include hS hT htr in
/-- One family: the constant of Lemma `thintiming` for `τ_j/2` and `ω/4`, and the interval of
times without bad rows. -/
theorem family_scale {ν τ κ ω : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hω : 0 < ω) (hω1 : ω ≤ 1)
    (hν : 0 < ν) (hν1 : ν ≤ τ / (4 * ((g : ℝ) + 1))) (hκ : 0 < κ)
    (hκ1 : κ ≤ τ / (4 * ((g : ℝ) + 1))) (hν2 : ν ≤ gamm g (τ / 2) (ω / 4) / 2)
    (hκ2 : κ ≤ gamm g (τ / 2) (ω / 4) / 2) {ω' : ℝ} (hω0 : 0 < ω')
    (h1 : ω' ≤ gamm g (τ / 2) (ω / 4) / 3) (h2 : ω' ≤ ω / 4) :
    ∃ T₀ : ℝ, ∀ M, T₀ ≤ M → ∃ t : ℝ, M ≤ t ∧ (1 + ω') * t ≤ (1 + ω) * M ∧
      ∀ t', t ≤ t' → t' ≤ (1 + ω') * t →
        ∀ x, ¬ Nested.BadRow (famD S pS xt ν τ κ) (gamm g (τ / 2) (ω / 4) / 3) t' x := by
  have hxt : ∀ l, xt l ∈ Fam.simplex S := fun l =>
    Fam.limSupport_sub S hS hT (Fam.xt_mem S pS xt htr l).1
  have hm : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) g]
  have hq : τ / (4 * ((g : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi := Fam.fam_i_one S pS xt hxt hν hν1 hκ hκ1 hτ hτ1
  have hb : ∀ i ℓ, 0 ≤ Fam.bprime S pS xt ν τ κ i ℓ := fun i ℓ =>
    Fam.bprime_nonneg S pS xt hxt (by linarith) hτ.le (by linarith) i ℓ
  set γ := gamm g (τ / 2) (ω / 4)
  have hω4 : 0 < ω / 4 := div_pos hω (by norm_num)
  have hγ0 : 0 < γ := gamm_pos g (by linarith) hω4
  have hγ1 : γ ≤ 1 := gamm_le_one g (by linarith) (by linarith) (by linarith)
  have nest : ∀ i t t', t ≤ t' → famD S pS xt ν τ κ i t ∣ famD S pS xt ν τ κ i t' :=
    fun i t t' h => Dfun_nest S hS (hb i) h
  obtain ⟨T₀, h⟩ := timing_all g (τ := τ / 2) (ω := ω / 4) (by linarith) (by linarith)
    (famD S pS xt ν τ κ) (fun i => Fam.beta S pS xt ν τ κ i)
    (fun i t _ => Fam.Dfun_pos S hS _ _) nest
    (fun i t ht => Dfun_log S hS (hb i) (by linarith))
    (fun i hil => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · have := hi.2.2.2 l
        change 1 - γ ≤ _
        linarith
      · exact absurd rfl hil) hi.2.1
  refine ⟨max T₀ 0, fun M hM => ?_⟩
  have hM0 := (le_max_right _ _).trans hM
  obtain ⟨t, t1, t2, t3⟩ := h M ((le_max_left _ _).trans hM)
  refine ⟨t, t1, ?_, fun t' a b => ?_⟩
  · have ht0 : (0 : ℝ) ≤ t := hM0.trans t1
    calc (1 + ω') * (t : ℝ) ≤ (1 + ω / 4) * ((1 + ω / 4) * M) :=
          mul_le_mul (by linarith) t2 ht0 (by linarith)
      _ ≤ (1 + ω) * M := by nlinarith [mul_nonneg hω.le hM0, mul_nonneg (mul_nonneg hω.le hω.le) hM0]
  · refine Nested.persist _ nest hγ0 (by linarith) t3 a (b.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (hM0.trans t1)

/-! ### The recursive choices of (c) -/

/-- The choices at a stage with state `(τ_j, ω_{j-1})`: `ν_j = κ_j`. -/
def cutoff (g : ℕ) (s : ℝ × ℝ) : ℝ :=
  min (gamm g (s.1 / 2) (s.2 / 4) / 2) (s.1 / (4 * ((g : ℝ) + 1)))

/-- `ω_j = min(γ_j/3, ω_{j-1}/4)`. -/
def nextω (g : ℕ) (s : ℝ × ℝ) : ℝ := min (gamm g (s.1 / 2) (s.2 / 4) / 3) (s.2 / 4)

theorem cutoff_pos (g : ℕ) {s : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) : 0 < cutoff g s :=
  lt_min (by have := gamm_pos g (τ := s.1 / 2) (ω := s.2 / 4) (by linarith) (by linarith); linarith)
    (by positivity)

theorem nextω_pos (g : ℕ) {s : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) : 0 < nextω g s :=
  lt_min (by have := gamm_pos g (τ := s.1 / 2) (ω := s.2 / 4) (by linarith) (by linarith); linarith)
    (by linarith)

include hS hT htr in
/-- The recursive construction of the families of (c): the sequences `τ_j`, `ν_j = κ_j` and
`ω_j` (with `ω 0 = ε`). -/
theorem choice_c {c ε : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ τ ν ω : ℕ → ℝ, Fam.FamChoice S T pS xt c N τ ν ν ∧ ω 0 = ε ∧
      ∀ j, 0 < τ j ∧ τ j ≤ 1 ∧ 0 < ω j ∧ ω j ≤ 1 ∧ ν j = cutoff g (τ j, ω j) ∧
        ω (j + 1) = nextω g (τ j, ω j) := by
  classical
  have step : ∀ s : ℝ × ℝ, ∃ τ', 0 < s.1 → 0 < s.2 → 0 < τ' ∧ τ' < s.1 ∧
      ∀ y ∈ Fam.limSupport S T \ Fam.regions S pS xt (cutoff g s) s.1, τ' < y pS := by
    intro s
    by_cases h : 0 < s.1 ∧ 0 < s.2
    · obtain ⟨τ', h'⟩ := Fam.choice_exists S hS hT pS xt htr (cutoff_pos g h.1 h.2) h.1
      exact ⟨τ', fun _ _ => h'⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose f hf using step
  let s : ℕ → ℝ × ℝ := fun j => Nat.rec (c / 2, ε) (fun _ s => (f s, nextω g s)) j
  have s0 : s 0 = (c / 2, ε) := rfl
  have sS : ∀ j, s (j + 1) = (f (s j), nextω g (s j)) := fun _ => rfl
  have pos : ∀ j, 0 < (s j).1 ∧ (s j).1 ≤ 1 ∧ 0 < (s j).2 ∧ (s j).2 ≤ 1 := by
    intro j
    induction j with
    | zero => rw [s0]; exact ⟨by simpa using hc0, by simp; linarith, hε, hε1⟩
    | succ j ih =>
      rw [sS]
      obtain ⟨a, b, c', d⟩ := ih
      have h := hf (s j) a c'
      refine ⟨h.1, (h.2.1.le).trans b, nextω_pos g a c', ?_⟩
      exact (min_le_right _ _).trans (by linarith)
  refine ⟨fun j => (s j).1, fun j => cutoff g (s j), fun j => (s j).2, ?_, rfl, fun j =>
    ⟨(pos j).1, (pos j).2.1, (pos j).2.2.1, (pos j).2.2.2, rfl, rfl⟩⟩
  have hf' := fun j => hf (s j) (pos j).1 (pos j).2.2.1
  exact { τ0 := (pos 0).1
          τc := by simp only [s0]; linarith
          ν_pos := fun j _ => cutoff_pos g (pos j).1 (pos j).2.2.1
          ν_le := fun j _ => min_le_right _ _
          κ_pos := fun j _ => cutoff_pos g (pos j).1 (pos j).2.2.1
          κ_le := fun j _ => min_le_right _ _
          succ_pos := fun j _ => (hf' j).1
          succ_lt := fun j _ => (hf' j).2.1
          succ_min := fun j _ => (hf' j).2.2 }

include hS hT htr in
/-- The nested intervals `I_1 ⊃ I_2 ⊃ …`: one interval of times without bad rows for the
families `j < N`. -/
theorem nested_intervals {τ ν ω : ℕ → ℝ}
    (h : ∀ j, 0 < τ j ∧ τ j ≤ 1 ∧ 0 < ω j ∧ ω j ≤ 1 ∧ ν j = cutoff g (τ j, ω j) ∧
      ω (j + 1) = nextω g (τ j, ω j)) (N : ℕ) :
    ∃ T₀ : ℝ, ∀ M₀, T₀ ≤ M₀ → ∃ M : ℝ, M₀ ≤ M ∧ (1 + ω N) * M ≤ (1 + ω 0) * M₀ ∧
      ∀ j < N, ∀ t', M ≤ t' → t' ≤ (1 + ω N) * M → ∀ x,
        ¬ Nested.BadRow (famD S pS xt (ν j) (τ j) (ν j)) (gamm g (τ j / 2) (ω j / 4) / 3) t' x := by
  induction N with
  | zero => exact ⟨0, fun M₀ _ => ⟨M₀, le_rfl, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  | succ N ih =>
    obtain ⟨T₀, h0⟩ := ih
    obtain ⟨a, b, c, d, hν, hω⟩ := h N
    have cp := cutoff_pos g (s := (τ N, ω N)) a c
    obtain ⟨T₁, h1⟩ := family_scale S hS hT pS xt htr (ν := ν N) (κ := ν N) a b c d
      (by rw [hν]; exact cp) (by rw [hν]; exact min_le_right _ _) (by rw [hν]; exact cp)
      (by rw [hν]; exact min_le_right _ _) (by rw [hν]; exact min_le_left _ _)
      (by rw [hν]; exact min_le_left _ _) (ω' := ω (N + 1))
      (by rw [hω]; exact nextω_pos g a c) (by rw [hω]; exact min_le_left _ _)
      (by rw [hω]; exact min_le_right _ _)
    refine ⟨max T₀ T₁, fun M₀ hM => ?_⟩
    obtain ⟨M, m1, m2, m3⟩ := h0 M₀ ((le_max_left _ _).trans hM)
    obtain ⟨t, t1, t2, t3⟩ := h1 M (((le_max_right _ _).trans hM).trans m1)
    refine ⟨t, m1.trans t1, t2.trans m2, fun j hj t' a' b' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact m3 j hj t' (t1.trans a') (b'.trans t2)
    · exact t3 t' a' b'

theorem ω_anti {τ ν ω : ℕ → ℝ}
    (h : ∀ j, 0 < τ j ∧ τ j ≤ 1 ∧ 0 < ω j ∧ ω j ≤ 1 ∧ ν j = cutoff g (τ j, ω j) ∧
      ω (j + 1) = nextω g (τ j, ω j)) : Antitone ω := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [(h j).2.2.2.2.2]
  exact (min_le_right _ _).trans (by linarith [(h j).2.2.1])

include hS hT htr in
/-- **The scales of (c)**, without Lemma `ev`. -/
theorem scales_c {c ε : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ (τ ν κ : ℕ → ℝ) (σ : ℝ), Fam.FamChoice S T pS xt c N τ ν κ ∧ 0 < σ ∧
      ∃ M₁ : ℝ, ∀ M₀, M₁ ≤ M₀ → ∃ H : ℕ, exp M₀ ≤ H ∧ log H ≤ (1 + ε) * M₀ ∧
        ∀ j : Fin N, NRAt σ (H : ℝ) (fun i =>
          Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i) (log (H : ℝ))) := by
  obtain ⟨τ, ν, ω, hF, h0, h⟩ := choice_c S hS hT pS xt htr hc0 hc hε hε1 N
  have ωN := (h N).2.2.1
  obtain ⟨T₀, hT₀⟩ := nested_intervals S hS hT pS xt htr h N
  refine ⟨τ, ν, ν, ω N / 3, hF, by linarith, max T₀ (1 / ω N), fun M₀ hM => ?_⟩
  obtain ⟨M, m1, m2, m3⟩ := hT₀ M₀ ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ ω N * M := by
    have := ((le_max_right _ _).trans hM).trans m1
    rw [div_le_iff₀ ωN] at this
    linarith
  have hM0 : 0 < M := by
    by_contra hn
    push Not at hn
    nlinarith
  have H1 : exp M ≤ (⌈exp M⌉₊ : ℝ) := Nat.le_ceil _
  have H0 : (0 : ℝ) < (⌈exp M⌉₊ : ℝ) := (exp_pos M).trans_le H1
  have l1 : M ≤ log (⌈exp M⌉₊ : ℝ) := by
    rw [← log_exp M]
    simpa only [log_exp] using log_le_log (exp_pos M) H1
  have l2 : log (⌈exp M⌉₊ : ℝ) ≤ (1 + ω N) * M := by
    have e1 : (⌈exp M⌉₊ : ℝ) ≤ exp (M + 1) := by
      have a := (Nat.ceil_lt_add_one (exp_pos M).le).le
      have b : (1 : ℝ) ≤ exp M := one_le_exp hM0.le
      have d : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      rw [exp_add]
      nlinarith
    have := log_le_log H0 e1
    rw [log_exp] at this
    linarith
  refine ⟨⌈exp M⌉₊, (exp_le_exp.mpr m1).trans H1, ?_, fun j => ?_⟩
  · rw [h0] at m2
    exact l2.trans m2
  · have hno : ∀ x, ¬ Nested.BadRow (famD S pS xt (ν j) (τ j) (ν j)) (3 * (ω N / 3))
        (log (⌈exp M⌉₊ : ℝ)) x := by
      intro x hx
      refine m3 j j.isLt _ l1 l2 x (badRow_mono ?_ (hM0.le.trans l1) hx)
      have a := ω_anti h (Nat.succ_le_of_lt j.isLt)
      have b : ω (j + 1) ≤ gamm g (τ j / 2) (ω j / 4) / 3 := by
        rw [(h j).2.2.2.2.2]
        exact min_le_left _ _
      have : ω N ≤ ω ((j : ℕ) + 1) := a
      linarith
    have := nr_of_noBad (famD S pS xt (ν j) (τ j) (ν j)) hno
    rw [exp_log H0] at this
    exact this

include hS hT htr in
/-- **The scales of (b)**: Lemma `thinnr` for every family, with
`σ ≤ min_j Δ_j²/(100(m+1))`. Conditional on Lemma `ev`. -/
theorem scales_b (hev : MinimalSumsHypothesis S) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (N : ℕ) :
    ∃ (τ ν κ : ℕ → ℝ) (σ : ℝ), Fam.FamChoice S T pS xt c N τ ν κ ∧ 0 < σ ∧
      ∃ H₁ : ℝ, ∀ H : ℝ, H₁ ≤ H → ∀ j : Fin N, NRAt σ H (fun i =>
        Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i) (log H)) := by
  obtain ⟨τ, ν, κ, hF⟩ := Fam.famChoice_exists S hS hT pS xt htr hc0 hc N
  have hxt : ∀ l, xt l ∈ Fam.simplex S := fun l =>
    Fam.limSupport_sub S hS hT (Fam.xt_mem S pS xt htr l).1
  let Δ : ℕ → ℝ := fun j => 1 - ∑ i, (1 - Fam.beta S pS xt (ν j) (τ j) (κ j) i)
  have hΔ : ∀ j < N, 0 < Δ j := fun j hj => by
    have h1 := (Fam.fam_i S hS hT pS xt htr hc hF hj).1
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
      Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i) (log H)) := by
    rw [Filter.eventually_all]
    intro j
    have hi := Fam.fam_i S hS hT pS xt htr hc hF j.isLt
    have hτ0 := hF.tau_pos S pS xt j j.isLt.le
    have hτ1 := hF.tau_le_c S pS xt j.isLt.le
    have hκ1 := hF.kappa_le_one S pS xt hc j.isLt
    exact no_relations S hS hev (m := g + 1) (hΔ j j.isLt) hσ (hσΔ j j.isLt)
      (Fam.one_le_cS S hS) _ hi.2.2.1
      (fun i => Fam.beta_le_one S pS xt hxt (hF.ν_pos j j.isLt).le hτ0.le (by linarith)
        (hF.κ_pos j j.isLt).le (by linarith) i)
      (by ring) (fun H i => Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i) (log H))
      (fun H hH i => Fam.le_D S hS _ (by linarith)) (fun H i => Fam.Dfun_pos S hS _ _)
      (fun H i => Fam.bS_Dfun S hS _ _)
  obtain ⟨H₁, h⟩ := Filter.eventually_atTop.mp hNR
  exact ⟨τ, ν, κ, σ, hF, hσ, H₁, h⟩

end
end CandidateI.Thin.Final
