import CandidateI.PrincipalNotation
import ArticleOne.I4ContactoAngleSupply
import ArticleOne.I4ContactoAngleInitialArea
import ArticleOne.I4ContactoAngleFaceAvailable

/-!
# Lemma 7.3 (`anglestage`): angles at a common scale

Article I, Section 7.3 (`phases.tex`, lines 336 to 349), for coprime integers `p, q > 1`. The
development uses the lemma merged with the tests that follow it
(`I4Contacto.Angles.angleSupplyWithAbscissae`); here the pairs `(a, v)`, the inverses of `q^v`
modulo `p^a` and the separation of the numbers `a log p` are stated as printed.

* `angles_core`: the selection at one scale, from the area estimate of Lemma 7.2.
* `angles_scale`: the choice of the parameters for every large `M`.
* `anglestage`: Lemma 7.3.
-/

set_option autoImplicit false

open I4Contacto I4Contacto.Angles Real Filter Topology
open scoped ENNReal Classical

noncomputable section
namespace CandidateI.Printed

/-- The selection of angles at one scale: more than `n` exponents `i`, with `i log p` in the strip
`[λW, λW + W]`, spaced by `19 t`, and each with an admissible angle. -/
theorem angles_core {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) :
    ∃ (K : ℕ) (lam eta₀ δ : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta₀ ∧ 0 < δ ∧
      ∀ {Z Y : ℝ} {H n : ℕ}, 1 ≤ Z → log q ≤ κ * Z → log p ≤ κ * Z →
        log p + 2 * log q ≤ C * Z → n ≤ B * Z → H ≤ exp (3 * (C * Z)) →
        let eta := δ * Z ^ (-(1 / beta))
        let t := κ * Z
        let W := t / eta
        let D := K * W
        let a := lam * W
        eta ≤ 1 → eta < eta₀ → 60 * (C * Z) ≤ a → 60 * (C * Z) ≤ Y - a - W →
        ∃ m : ℕ, Y ≤ m * log q ∧ m * log q ≤ Y + D + a + W + log q ∧
          ∃ S : Finset ℕ, n < S.card ∧
          (∀ i ∈ S, i * log p ∈ Set.Icc a (a + W) ∧
            good p q H (exp (-40 * (C * Z))) i (second p q m i)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → i * log p + 19 * t ≤ j * log p := by
  let g := 1 - beta
  have pg : 0 < g := sub_pos.mpr betaLtOne
  have hg : g < 1 := by unfold g; linarith [betaPos]
  have entropy : (2 : ℝ) ^ (2 - g) = 3 := by
    rw [show 2 - g = 1 + beta by unfold g; ring]
    exact entropyIdentity
  obtain ⟨K, lam, eta₀, c, k, pLam, lam1, pη, pc, area⟩ := atlasArea pg hg entropy
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨δ, pδ, large⟩ := areaToCount (K := (K : ℝ)) (lam := lam) (κ := κ) (N := B) (c := c)
    (q := log q) (by positivity) pLam.le pκ pB pc pq.le
  refine ⟨K, lam, eta₀, δ, k, pLam, lam1, pη, pδ, ?_⟩
  intro Z Y H n pZ qt pt PZ nZ cap eta t W D a eW e₀ lo hi
  have peta : 0 < eta := by unfold eta; positivity
  have pW : 0 < W := by unfold W t; positivity
  let P := log p + 2 * log q
  have pP : 0 ≤ P := by unfold P; linarith [log_natCast_nonneg p, log_natCast_nonneg q]
  have pCZ : 1 ≤ C * Z := one_le_mul_of_one_le_of_one_le pC pZ
  have PX : P ≤ C * Z := PZ
  have two : 2 ≤ exp (C * Z) := by linarith [add_one_le_exp (C * Z)]
  have sq : (H : ℝ) ^ 2 ≤ exp (6 * (C * Z)) := by
    rw [show 6 * (C * Z) = 3 * (C * Z) + 3 * (C * Z) by ring, exp_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  have cost : 2 * exp (-40 * (C * Z)) * exp (20 * (C * Z)) ≤ exp (-(2 * P)) := by
    rw [mul_assoc, ← exp_add]
    exact (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans
      (by rw [← exp_add, exp_le_exp]; linarith)
  have gap : 2 * (exp P) ^ 2 * ((H : ℝ) ^ 2) ^ 2 < exp (20 * (C * Z)) := by
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right two (sq_nonneg _))
      (pow_le_pow_left₀ (sq_nonneg _) sq 2) (by positivity) (by positivity)) ?_
    simp only [pow_two, ← exp_add, exp_lt_exp]
    linarith
  have ht : 2 * (H : ℝ) ^ 2 < exp (Y - a - W) :=
    lt_of_le_of_lt (mul_le_mul two sq (by positivity) (exp_pos _).le)
      (by rw [← exp_add, exp_lt_exp]; linarith)
  have pa : 0 ≤ a := by linarith
  have pD : 0 ≤ D := by unfold D; positivity
  refine construction cop hp hq (exp_pos _) cost (le_refl P) gap pa (by linarith) pW.le pD pt qt
    (cap.trans_lt (exp_lt_exp.mpr (by linarith))) ht (by linarith)
    (by rw [← exp_add, one_le_exp_iff]; linarith) ?_
  intro A _ positive
  have sep (i) (hi : i ∈ A.s) (j) (hj : j ∈ A.s) (ne : i ≠ j) (x y : ℝ)
      (u : region (A.w i) P (exp (20 * (C * Z))) x y)
      (v : region (A.w j) P (exp (20 * (C * Z))) x y) : False :=
    ne ((A.eq i hi).symm.trans ((separate cop (by omega) (by omega) _ _ (A.size i hi) (A.size j hj)
      gap u v).trans (A.eq j hj)))
  have eq : eta * W = t := by unfold W; rw [mul_div_cancel₀ _ peta.ne']
  have h := area A (exp_pos _) sep positive Y W eta pW peta eW e₀
  rw [eq] at h
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (large pZ qt nZ)).trans_le h

/-- For every large `M`, with `Z = log M`: a level `m` with
`M + P Z ≤ m log q ≤ M + P Z + A Z^{1 + 1/β}`, and more than `B Z` exponents `i` with
`0 < i log p ≤ A Z^{1 + 1/β}`, spaced by `19 κ Z`, all with admissible angles. -/
theorem angles_scale {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C P : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) (pP : 0 ≤ P) :
    ∃ A > 0, ∀ᶠ M : ℝ in atTop,
      let Z := log M
      ∃ m : ℕ, M + P * Z ≤ m * log q ∧ m * log q ≤ M + P * Z + A * Z ^ exponent ∧
        ∃ S : Finset ℕ, ⌈B * Z⌉₊ < S.card ∧
        (∀ i ∈ S, 0 < i * log p ∧ i * log p ≤ A * Z ^ exponent ∧ i * log p < m * log q ∧
          good p q ⌊exp (3 * (C * Z))⌋₊ (exp (-40 * (C * Z))) i (second p q m i)) ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → i * log p + 19 * (κ * Z) ≤ j * log p := by
  obtain ⟨K, lam, eta₀, δ, k, pLam, lam1, pη, pδ, init⟩ :=
    angles_core cop hp hq pκ (show 0 ≤ B + 1 by linarith) pC
  let Z := log
  let e := fun M : ℝ => δ * (Z M) ^ (-(1 / beta))
  let W := fun M : ℝ => κ * Z M / e M
  let win := (K + lam + 1) * (κ / δ) + log q
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pwin : 0 < win := by unfold win; positivity
  refine ⟨win, pwin, ?_⟩
  have Zbig : Tendsto Z atTop atTop := tendsto_log_atTop
  have eSmall : Tendsto e atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (div_pos one_pos betaPos)).comp Zbig).const_mul δ
    simpa only [e, mul_zero, Function.comp_apply] using this
  have expSmall (r : ℝ) : Tendsto (fun M => (Z M) ^ r / M) atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 one_pos).comp Zbig
    apply a.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M h
    change (log M) ^ r * exp (-(1 : ℝ) * log M) = (log M) ^ r / M
    rw [neg_mul, one_mul, exp_neg, exp_log h, div_eq_mul_inv]
  have power (M : ℝ) (z : 0 < Z M) : W M = κ / δ * (Z M) ^ exponent := widthPower z
  have tiny : Tendsto (fun M => ((lam + 1) * W M + 60 * C * Z M) / M) atTop (𝓝 0) := by
    have a := (expSmall exponent).const_mul ((lam + 1) * (κ / δ))
    have b : Tendsto (fun M => Z M / M) atTop (𝓝 0) := by simpa using expSmall 1
    have h := a.add (b.const_mul (60 * C))
    apply (show Tendsto (fun M => (lam + 1) * (κ / δ) * ((Z M) ^ exponent / M) +
      60 * C * (Z M / M)) atTop (𝓝 0) by simpa only [mul_zero, add_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M h
    rw [power M (log_pos h)]
    ring
  have tall : Tendsto (fun M => (Z M) ^ (1 / beta)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos one_pos betaPos)).comp Zbig
  filter_upwards [eventually_gt_atTop (1 : ℝ), Zbig.eventually_ge_atTop 1,
    Zbig.eventually_ge_atTop (log p / κ), Zbig.eventually_ge_atTop (log q / κ),
    Zbig.eventually_ge_atTop ((log p + 2 * log q) / C),
    eSmall.eventually (gt_mem_nhds (lt_min zero_lt_one pη)),
    tiny.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    tall.eventually (eventually_ge_atTop ((60 * C) / (lam * (κ / δ))))]
    with M pM zm z1 z2 z3 small mt atall
  have pz : 0 < Z M := by linarith
  have pCpos : 0 < C := by linarith
  have zp : log p ≤ κ * Z M := by
    rw [mul_comm]
    exact (div_le_iff₀ pκ).mp z1
  have zq : log q ≤ κ * Z M := by
    rw [mul_comm]
    exact (div_le_iff₀ pκ).mp z2
  have Pz : log p + 2 * log q ≤ C * Z M := by
    have h := (div_le_iff₀ pCpos).mp z3
    linarith
  have low : 60 * (C * Z M) ≤ lam * W M := by
    have h := (div_le_iff₀ (by positivity : 0 < lam * (κ / δ))).mp atall
    have e : (Z M) ^ exponent = Z M * (Z M) ^ (1 / beta) := by rw [exponent, rpow_add pz, rpow_one]
    rw [power M pz, e]
    nlinarith only [mul_le_mul_of_nonneg_right h pz.le]
  have high : 60 * (C * Z M) ≤ M + P * Z M - lam * W M - W M := by
    have e := (div_lt_iff₀ (by linarith : 0 < M)).mp mt
    nlinarith only [e, mul_nonneg pP pz.le]
  have ncap : (⌈B * Z M⌉₊ : ℝ) ≤ (B + 1) * Z M :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)
  obtain ⟨m, ml, mu, S, sn, angle, apart⟩ := init zm zq zp Pz ncap (Nat.floor_le (by positivity))
    (small.trans_le (min_le_left _ _)).le (small.trans_le (min_le_right _ _)) low high
  have ez := power M pz
  have zpow : 0 ≤ (Z M) ^ exponent := by positivity
  have κδ : 0 ≤ κ / δ := by positivity
  have pCZ : 0 < C * Z M := mul_pos pCpos pz
  refine ⟨m, ml, mu.trans ?_, S, sn, fun i hi => ?_, apart⟩
  · have ex : 0 ≤ exponent := by unfold exponent; have h := betaPos; positivity
    have one : 1 ≤ (Z M) ^ exponent := one_le_rpow zm ex
    change M + P * Z M + K * W M + lam * W M + W M + log q ≤ M + P * Z M + win * (Z M) ^ exponent
    rw [ez]
    unfold win
    nlinarith only [mul_le_mul_of_nonneg_left one pq.le]
  · obtain ⟨⟨l, u⟩, g⟩ := angle i hi
    change lam * W M ≤ i * log p at l
    change i * log p ≤ lam * W M + W M at u
    refine ⟨by linarith, u.trans ?_, by linarith, g⟩
    change lam * W M + W M ≤ win * (Z M) ^ exponent
    rw [ez]
    unfold win
    nlinarith only [mul_nonneg (show 0 ≤ (K : ℝ) * (κ / δ) by positivity) zpow,
      mul_nonneg pq.le zpow]

/-- **Lemma 7.3 (`anglestage`).** Fix coprime integers `p, q > 1` and constants `d`, `s₀`, `C = C_*`,
`P = P_*`. For every sufficiently large integer `M` put `N = ⌈10¹⁰ d² log G⌉`, `G = M²`. There is an
integer `m` with `0 ≤ m log q - P log M - M ≤ A (log M)^{1 + 1/β}`, `β = log₂ 3 - 1`, and `2N` pairs of
positive integers `(a, v)` with `v = m - ⌊a log_q p⌋` such that the inverse `x` of `q^v` modulo `p^a`,
divided by `p^a`, satisfies (initial): `‖h x/p^a‖ > M^{-40C}` for `1 ≤ h ≤ M^{3C}`. The numbers
`a log p` are at most `ω(M) M`, where `ω(M) → 0`, and mutually separated by at least
`10 (P + s₀ + 2) log M`.
Uses: none.
Difference: `P ≥ 0` is allowed (the paper has `P_* ≥ 100`), and `d`, `s₀` may be any natural
numbers. -/
theorem anglestage {p q : ℕ} (coprime : p.Coprime q) (hp : 1 < p) (hq : 1 < q) (d s₀ : ℕ)
    {C P : ℝ} (hC : 1 ≤ C) (hP : 0 ≤ P) :
    ∃ (A : ℝ) (ω : ℕ → ℝ) (M₀ : ℕ), Tendsto ω atTop (𝓝 0) ∧ ∀ M : ℕ, M₀ ≤ M →
      ∃ m : ℕ, 0 ≤ m * log q - P * log M - M ∧
        m * log q - P * log M - M ≤ A * log M ^ (1 + 1 / (log 3 / log 2 - 1)) ∧
        ∃ a v : Fin (2 * ⌈(10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * log ((M : ℝ) ^ 2)⌉₊) → ℕ,
          (∀ i, 0 < a i ∧ 0 < v i ∧ v i + ⌊a i * logb q p⌋₊ = m ∧
            ∃ x : ℕ, x < p ^ a i ∧ x * q ^ v i ≡ 1 [MOD p ^ a i] ∧
              ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (M : ℝ) ^ (3 * C) →
                (M : ℝ) ^ (-40 * C) <
                  |h * ((x : ℝ) / (p : ℝ) ^ a i) - round (h * ((x : ℝ) / (p : ℝ) ^ a i))|) ∧
          (∀ i, a i * log p ≤ ω M * M) ∧
          ∀ i j, i ≠ j → 10 * (P + s₀ + 2) * log M ≤ |a i * log p - a j * log p| := by
  let B : ℝ := 4 * 10 ^ 10 * (d : ℝ) ^ 2 + 2
  have pB : 0 ≤ B := by unfold B; positivity
  obtain ⟨A, _, large⟩ := angles_scale coprime hp hq
    (κ := P + s₀ + 2) (B := B) (P := P) (by positivity) pB hC hP
  have lp : 0 < log p := log_pos (by exact_mod_cast hp)
  have lq : 0 < log q := log_pos (by exact_mod_cast hq)
  have Zbig : Tendsto log atTop atTop := tendsto_log_atTop
  have expSmall : Tendsto (fun M : ℝ => A * ((log M) ^ exponent / M)) atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero exponent 1 one_pos).comp Zbig
    have b : Tendsto (fun M : ℝ => (log M) ^ exponent / M) atTop (𝓝 0) := by
      apply a.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M h
      change (log M) ^ exponent * exp (-(1 : ℝ) * log M) = (log M) ^ exponent / M
      rw [neg_mul, one_mul, exp_neg, exp_log h, div_eq_mul_inv]
    simpa using b.const_mul A
  have all := large.and ((Zbig.eventually_ge_atTop 1).and (eventually_gt_atTop 1))
  obtain ⟨M₀, h⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually all)
  refine ⟨A, fun M => A * (log M ^ exponent / M), M₀,
    expSmall.comp tendsto_natCast_atTop_atTop, fun M hM => ?_⟩
  obtain ⟨⟨m, ml, mu, S, sn, angle, apart⟩, z1, pM⟩ := h M hM
  have pos : (0 : ℝ) < M := by linarith
  let n := 2 * ⌈(10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * log ((M : ℝ) ^ 2)⌉₊
  have count : n ≤ S.card := by
    refine le_trans ?_ sn.le
    have e : (⌈(10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * log ((M : ℝ) ^ 2)⌉₊ : ℝ) ≤
        2 * 10 ^ 10 * (d : ℝ) ^ 2 * log M + 1 := by
      refine (Nat.ceil_lt_add_one ?_).le.trans (le_of_eq ?_)
      · rw [log_pow]
        positivity
      · rw [log_pow]
        push_cast
        ring
    have b : ((n : ℕ) : ℝ) ≤ (⌈B * log M⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      unfold n B
      push_cast
      nlinarith [sq_nonneg (d : ℝ)]
    exact_mod_cast b
  let f : Fin n ↪o ℕ := S.orderEmbOfCardLe count
  have mem (i : Fin n) : f i ∈ S := S.orderEmbOfCardLe_mem count i
  refine ⟨m, by linarith, ?_, f, fun i => second p q m (f i), fun i => ?_, fun i => ?_, ?_⟩
  · have e : (1 : ℝ) + 1 / (log 3 / log 2 - 1) = exponent := rfl
    rw [e]
    linarith
  · obtain ⟨apos, -, below, A₁, A₂, bezout, adm⟩ := angle _ (mem i)
    have diag := (diagonal (p := p) (q := q) (m := m) (i := f i) hq below.le).1
    have vpos : 0 < second p q m (f i) := by
      by_contra z
      have z' : second p q m (f i) = 0 := by omega
      rw [z', Nat.cast_zero, zero_mul, add_zero] at diag
      linarith
    have fpos : 0 < f i := by
      by_contra z
      have z' : f i = 0 := by omega
      rw [z', Nat.cast_zero, zero_mul] at apos
      exact lt_irrefl _ apos
    refine ⟨fpos, vpos, ?_, ?_⟩
    · have e : (f i : ℝ) * logb q p = f i * log p / log q := by rw [logb, mul_div_assoc]
      have v : second p q m (f i) = m - ⌊f i * log p / log q⌋₊ := rfl
      rw [e]
      change second p q m (f i) + _ = m
      rw [v]
      rw [v] at vpos
      omega
    · -- the least nonnegative inverse
      have ppos : 0 < p ^ f i := pow_pos (by omega) _
      have ppos' : (0 : ℤ) < ((p ^ f i : ℕ) : ℤ) := by exact_mod_cast ppos
      let x : ℤ := A₁ % ((p ^ f i : ℕ) : ℤ)
      have x0 : 0 ≤ x := Int.emod_nonneg _ ppos'.ne'
      obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le x0
      have split : A₁ = y + ((p ^ f i : ℕ) : ℤ) * (A₁ / ((p ^ f i : ℕ) : ℤ)) := by
        rw [← hy]
        exact (Int.emod_add_mul_ediv _ _).symm
      refine ⟨y, ?_, ?_, fun h h1 h2 => ?_⟩
      · have := Int.emod_lt_of_pos A₁ ppos'
        change x < _ at this
        rw [hy] at this
        exact_mod_cast this
      · rw [← Int.natCast_modEq_iff]
        push_cast
        refine (Int.modEq_iff_dvd.mpr ⟨-A₂ + (A₁ / ((p ^ f i : ℕ) : ℤ)) *
          (q : ℤ) ^ second p q m (f i), ?_⟩ : _ ≡ 1 [ZMOD (p : ℤ) ^ f i])
        have s := split
        push_cast at s bezout ⊢
        linear_combination -bezout + (q : ℤ) ^ second p q m (f i) * s
      · have cap : h ≤ ⌊exp (3 * (C * log M))⌋₊ := by
          refine Nat.le_floor (h2.trans_eq ?_)
          rw [rpow_def_of_pos pos]
          congr 1
          ring
        have test := adm h h1 cap (round (h * ((y : ℝ) / (p : ℝ) ^ f i)) +
          h * (A₁ / ((p ^ f i : ℕ) : ℤ)))
        have pn : ((p : ℝ) ^ f i) ≠ 0 := by
          have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
          positivity
        have val : (A₁ : ℝ) / (p : ℝ) ^ f i =
            (y : ℝ) / (p : ℝ) ^ f i + ((A₁ / ((p ^ f i : ℕ) : ℤ) : ℤ) : ℝ) := by
          have s := congrArg (Int.cast (R := ℝ)) split
          push_cast at s
          rw [div_add' _ _ _ pn, s]
          congr 1
          push_cast
          ring
        have eps : (M : ℝ) ^ (-40 * C) = exp (-40 * (C * log M)) := by
          rw [rpow_def_of_pos pos]
          congr 1
          ring
        rw [eps]
        refine test.trans_eq ?_
        rw [val]
        congr 1
        push_cast
        ring
  · refine (angle _ (mem i)).2.1.trans (le_of_eq ?_)
    change A * log M ^ exponent = A * (log M ^ exponent / M) * M
    rw [mul_assoc, div_mul_cancel₀ _ pos.ne']
  · intro i j ne
    have step (i j : Fin n) (lt : i < j) :
        10 * (P + s₀ + 2) * log M ≤ |f i * log p - f j * log p| := by
      have g := apart _ (mem i) _ (mem j) (f.lt_iff_lt.mpr lt)
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have nn : 0 ≤ (P + s₀ + 2) * log M := by positivity
      linarith
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact step i j lt
    · rw [abs_sub_comm]
      exact step j i lt

end CandidateI.Printed
