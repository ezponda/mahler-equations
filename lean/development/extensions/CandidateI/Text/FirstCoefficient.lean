import CandidateI.Printed.SparseContact
import ArticleOne.I4BaseFirst

/-!
# Article I, Section 14: the paragraph "The first coefficient"

For the polynomial `P(z, Y)` of the identity (sp:identity) put `Z(z) = P(z, g(z)) = ∑ z_i z^i`, where `g` are the chosen section columns. `first_coefficient` states the
estimates of the paragraph, in the printed order: the exponents of `Z` are multiples of `m`; house and common denominator of the `z_i` up to `N`; the bound for all `z_i`; `w = ord_0 Z ≤ N/2`;
the lower bound for `|z_w|`; `|α^{-w} Z(α) - z_w| = o(|z_w|)`; the lower bounds for `|Z(α)|`.

Notation, for a height `H`: `m = s.m H` is the modulus of Lemma 14.2, `N = ⌊exp(upperCut H m δ)⌋`, `e = [E : ℚ]` and `κ = -log |α|`. A printed `o(m)` is a term `η m` with `η > 0` arbitrary
and `H` large in terms of `η`.

The last step of the paragraph, `log|A(ξ)| ≥ -O(N)`, is `I4Base.First.scaleFree`.
-/

set_option autoImplicit false

open ArticleI I4Dispersa I4Base.Reduction I4Base.First Finset Filter Real
open CandidateI.Printed (sectionSeries substitute)
open scoped Classical

namespace CandidateI.Text.FirstCoefficient
noncomputable section

variable {S : Alphabet} {E ι : Type} [Field E] [NumberField E] [Fintype ι] {B : ι → MvPowerSeries S E}

/-! ### The objects of the paragraph -/

/-- The polynomials `P(z, Y) = ∑ a_{t,ν} z^t Y^ν ≠ 0` of the construction: `a_{t,ν} ∈ ℤ`, `0 ≤ t ≤ H`, `|ν| ≤ d`, `t + ∑_j r_j ν_j ≡ 0 (mod m)` and `|a_{t,ν}| ≤ exp(ε m)`. Here `r_j` is the residue class of
the `j`-th section. -/
structure IsAuxiliary {m D₀ : ℕ} (C : SectionBasis B m D₀) (H d : ℕ) (ε : ℝ) (P : MvPolynomial (Fin C.R) (Polynomial ℤ)) : Prop where
  nonzero : P ≠ 0
  degree_z : ∀ ν, (P.coeff ν).natDegree ≤ H
  degree_Y : P.totalDegree ≤ d
  congruence : ∀ ν t, (P.coeff ν).coeff t ≠ 0 → (t : ZMod m) + ∑ j, (ν j : ZMod m) * C.res j = 0
  bound : ∀ ν t, |((P.coeff ν).coeff t : ℝ)| ≤ exp (ε * m)

/-- `Z(z) = P(z, g(z))`. -/
def composite {R : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℤ)) (g : Fin R → PowerSeries ℂ) : PowerSeries ℂ :=
  substitute (P.map (Polynomial.mapRingHom (Int.castRingHom ℂ))) g

/-- The number `P(x, y)`. -/
def evaluate {R : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℤ)) (x : ℂ) (y : Fin R → ℂ) : ℂ :=
  P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x) y

/-- The estimates of "The first coefficient" for `Z(z) = ∑ z_i z^i` at a point `a` with `|a| = exp(-κ)`. -/
structure Estimates (τ : E →+* ℂ) (m N : ℕ) (κ ε η c : ℝ) (a : ℂ) (z : ℕ → ℂ) (Za : ℂ) : Prop where
  /-- "The congruence in the construction puts every exponent of `Z` in `mℤ`." -/
  exponents : ∀ i, z i ≠ 0 → m ∣ i
  /-- `log house(z_i) ≤ ε m + o(m)` and `D_Z z_i ∈ O_E` for `i ≤ N`, with `log D_Z = o(m)`. -/
  house : ∃ D_Z : ℕ, 0 < D_Z ∧ log D_Z ≤ η * m ∧
    ∀ i ≤ N, ∃ x : E, τ x = z i ∧ (∀ σ : E →+* ℂ, ‖σ x‖ ≤ exp ((ε + η) * m)) ∧ IsIntegral ℤ ((D_Z : E) * x)
  /-- `log⁺|z_i| ≤ ε m + o(m) + C_Z log(2 + i)` for every `i`. -/
  growth : ∀ i, ‖z i‖ ≤ exp ((ε + η) * m + c * log (2 + i))
  /-- `Z(a) = ∑ z_i a^i`. -/
  value : HasSum (fun i => z i * a ^ i) Za
  /-- `w = ord_0 Z ≤ N/2`; `|z_w| ≥ exp(-(e-1) ε m - o(m))`; `|a^{-w} Z(a) - z_w| ≤ exp(-(κ-ε) m + o(m)) = o(|z_w|)`; `|Z(a)| ≥ |a|^w |z_w|/2 ≥ exp(-(κ+1) N)`. -/
  first : ∃ w ≤ N / 2, (z w ≠ 0 ∧ ∀ i < w, z i = 0) ∧
    exp (-((((Module.finrank ℚ E : ℝ) - 1) * ε + η) * m)) ≤ ‖z w‖ ∧
    ‖Za / a ^ w - z w‖ ≤ exp (-((κ - ε - η) * m)) ∧ ‖Za / a ^ w - z w‖ ≤ η * ‖z w‖ ∧
    ‖a‖ ^ w * ‖z w‖ / 2 ≤ ‖Za‖ ∧ exp (-((κ + 1) * N)) ≤ ‖Za‖

/-! ### Listing the monomials of `P` -/

/-- The indices `(ν, t)` of the nonzero coefficients. -/
def terms {R : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℤ)) (H : ℕ) : Finset ((Fin R →₀ ℕ) × ℕ) :=
  (P.support ×ˢ range (H + 1)).filter fun j => (P.coeff j.1).coeff j.2 ≠ 0

theorem eval₂_eq_sum {R H : ℕ} {A : Type} [CommRing A] (P : MvPolynomial (Fin R) (Polynomial ℤ)) (deg : ∀ ν, (P.coeff ν).natDegree ≤ H) (ψ : Polynomial ℤ →+* A)
    (g : Fin R → A) :
    P.eval₂ ψ g = ∑ j : ↥(terms P H), ((P.coeff j.val.1).coeff j.val.2 : A) * ((∏ i ∈ j.val.1.support, g i ^ j.val.1 i) * ψ Polynomial.X ^ j.val.2) := by
  let f : (Fin R →₀ ℕ) × ℕ → A := fun j => ((P.coeff j.1).coeff j.2 : A) * ((∏ i ∈ j.1.support, g i ^ j.1 i) * ψ Polynomial.X ^ j.2)
  change _ = ∑ j : ↥(terms P H), f j.val
  have drop : ∑ j ∈ P.support ×ˢ range (H + 1) with (P.coeff j.1).coeff j.2 ≠ 0, f j = ∑ j ∈ P.support ×ˢ range (H + 1), f j :=
    Finset.sum_filter_of_ne fun j _ h e => h (by simp only [f, e, Int.cast_zero, zero_mul])
  rw [Finset.sum_coe_sort (terms P H) f, terms, drop, Finset.sum_product, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have p := (P.coeff ν).as_sum_range' (H + 1) (Nat.lt_succ_of_le (deg ν))
  conv_lhs => rw [p]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have cst (n : ℤ) : ψ (Polynomial.C n) = (n : A) := eq_intCast (ψ.comp Polynomial.C) n
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, cst]
  ring

theorem composite_eq {R H : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℤ)) (deg : ∀ ν, (P.coeff ν).natDegree ≤ H) (g : Fin R → PowerSeries ℂ) :
    composite P g = auxiliary g (fun j : ↥(terms P H) => j.val.2) (fun j => j.val.1) (fun j => (((P.coeff j.val.1).coeff j.val.2 : ℤ) : ℂ)) := by
  rw [composite, substitute, MvPolynomial.eval₂_map, eval₂_eq_sum P deg, auxiliary]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.smul_eq_C_mul, map_intCast]
  simp

theorem evaluate_eq {R H : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℤ)) (deg : ∀ ν, (P.coeff ν).natDegree ≤ H) (x : ℂ) (y : Fin R → ℂ) :
    evaluate P x y = plug y x (fun j : ↥(terms P H) => j.val.2) (fun j => j.val.1) (fun j => (((P.coeff j.val.1).coeff j.val.2 : ℤ) : ℂ)) := by
  rw [evaluate, eval₂_eq_sum P deg, plug]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

omit [NumberField E] in
/-- The listed monomials of an auxiliary polynomial. -/
theorem box {m D₀ H d : ℕ} {ε : ℝ} {C : SectionBasis B m D₀} {P : MvPolynomial (Fin C.R) (Polynomial ℤ)} (aux : IsAuxiliary C H d ε P) :
    Box C H d ε (fun j : ↥(terms P H) => j.val.2) (fun j => j.val.1) (fun j => (P.coeff j.val.1).coeff j.val.2) := by
  have mem (j : ↥(terms P H)) := Finset.mem_filter.mp j.property
  refine ⟨fun j k e => Subtype.ext (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)), fun j => ⟨?_, ?_⟩, fun j => ?_, fun j => aux.bound _ _, fun zero => ?_⟩
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (mem j).1).2)
  · exact (MvPolynomial.le_totalDegree (Finset.mem_product.mp (mem j).1).1).trans aux.degree_Y
  · refine (congrArg (((j.val.2 : ℕ) : ZMod m) + ·) ?_).trans (aux.congruence _ _ (mem j).2)
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ out => ?_
    rw [Finsupp.notMem_support_iff.mp out, Nat.cast_zero, zero_mul]
  · obtain ⟨ν, hν⟩ := MvPolynomial.ne_zero_iff.mp aux.nonzero
    refine hν (Polynomial.ext fun t => ?_)
    rw [Polynomial.coeff_zero]
    by_contra ne
    have le : t ≤ H := (Polynomial.le_natDegree_of_ne_zero ne).trans (aux.degree_z ν)
    exact ne (congrFun zero ⟨(ν, t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨MvPolynomial.mem_support_iff.mpr hν, Finset.mem_range.mpr (Nat.lt_succ_of_le le)⟩, ne⟩⟩)

/-! ### Elementary estimates -/

/-- The cost at index `i`: a multiple of `log(2+i)` and the cost at any other index. -/
theorem overhead_le {K : ℝ} (K0 : 0 ≤ K) (H R q N i : ℕ) :
    overhead K H R q i ≤ (3 * K / log 2 + 1) * q * log (2 + i) + overhead K H R q N := by
  have log2 : 0 < log 2 := log_pos one_lt_two
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have l1 : 0 ≤ log (i + 1 : ℝ) := log_nonneg (by linarith)
  have l2 : log (i + 1 : ℝ) ≤ log (2 + i) := log_le_log (by linarith) (by linarith)
  have l3 : log 2 ≤ log (2 + i : ℝ) := log_le_log two_pos (by linarith)
  have dep : (depth i : ℝ) ≤ 3 * (log (2 + i) / log 2) := by
    have up := (Nat.ceil_lt_add_one (div_nonneg l1 log2.le)).le
    have a : log (i + 1 : ℝ) / log 2 ≤ log (2 + i) / log 2 := div_le_div_of_nonneg_right l2 log2.le
    have b : 1 ≤ log (2 + i : ℝ) / log 2 := (one_le_div log2).mpr l3
    rw [depth, Nat.cast_add, Nat.cast_one]
    linarith
  have main : (depth i : ℝ) * K + log (i + 1) ≤ (3 * K / log 2 + 1) * log (2 + i) := by
    have c := mul_le_mul_of_nonneg_right dep K0
    have eq : 3 * (log (2 + i : ℝ) / log 2) * K = 3 * K / log 2 * log (2 + i) := by ring
    rw [eq] at c
    linarith
  have head := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α := ℝ) q)
  have n0 : 0 ≤ (q : ℝ) * ((depth N : ℝ) * K + log (N + 1 : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) K0) (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])))
  rw [overhead, overhead]
  linarith

/-- The tail after the first coefficient: if `z_i = 0` for `i < w + m`, `i ≠ w`, and `|z_{w+j}| ≤ exp(A + b j)`, then
`|a^{-w} Z(a) - z_w| ≤ exp(A - (κ - b) m)/(1 - exp(-(κ - b)))`. -/
theorem tail {z : ℕ → ℂ} {a Za : ℂ} {κ A b : ℝ} {w m : ℕ} (ha : ‖a‖ = exp (-κ)) (lt : b < κ) (sum : HasSum (fun i => z i * a ^ i) Za)
    (isol : ∀ i < w + m, i ≠ w → z i = 0) (up : ∀ j, ‖z (w + j)‖ ≤ exp (A + b * j)) :
    ‖Za / a ^ w - z w‖ ≤ exp (A - (κ - b) * m) * (1 - exp (-(κ - b)))⁻¹ := by
  obtain ⟨ρ, hρ⟩ : ∃ r : ℝ, r = exp (-(κ - b)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := hρ ▸ exp_pos _
  have ρ1 : ρ < 1 := by rw [hρ, exp_lt_one_iff]; linarith
  have a0 : 0 < ‖a‖ := ha ▸ exp_pos _
  have an : a ^ w ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp a0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = exp A * ‖a‖ ^ w * (ρ ^ w)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have est : ‖Za - z w * a ^ w‖ ≤ c * ρ ^ (w + m) * (1 - ρ)⁻¹ := by
    refine (sum.sub (hasSum_ite_eq w (z w * a ^ w))).norm_le_of_bounded (majorSum ρ0.le ρ1 c (w + m)) fun i => ?_
    have nn : 0 ≤ major c ρ (w + m) i := by
      unfold major
      split <;> positivity
    by_cases e : i = w
    · subst e
      simpa using nn
    rw [ite_eq_right e, sub_zero]
    by_cases lo : w + m ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right w m).trans lo)
      have aj : ‖a‖ ^ j * exp (b * j) = ρ ^ j := by
        rw [ha, hρ, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
        exact congrArg exp (by ring)
      have cj : c * ρ ^ (w + j) = exp A * ‖a‖ ^ w * ρ ^ j := by
        rw [hc, pow_add, mul_assoc, ← mul_assoc _ (ρ ^ w), inv_mul_cancel₀ (pow_ne_zero _ ρ0.ne'), one_mul]
      rw [major, ite_eq_left lo, cj, norm_mul, norm_pow, pow_add]
      calc ‖z (w + j)‖ * (‖a‖ ^ w * ‖a‖ ^ j) ≤ exp (A + b * j) * (‖a‖ ^ w * ‖a‖ ^ j) := mul_le_mul_of_nonneg_right (up j) (by positivity)
        _ = exp A * ‖a‖ ^ w * (‖a‖ ^ j * exp (b * j)) := by rw [exp_add]; ring
        _ = exp A * ‖a‖ ^ w * ρ ^ j := by rw [aj]
    · rw [isol i (lt_of_not_ge lo) e, zero_mul, norm_zero]
      exact nn
  have eq : Za / a ^ w - z w = (Za - z w * a ^ w) / a ^ w := by
    rw [sub_div, mul_div_cancel_right₀ _ an]
  have pm : exp (A - (κ - b) * m) = exp A * ρ ^ m := by
    rw [hρ, ← exp_nat_mul, ← exp_add]
    exact congrArg exp (by ring)
  rw [eq, norm_div, norm_pow, div_le_iff₀ (pow_pos a0 w), pm, ← hρ]
  refine est.trans_eq ?_
  rw [hc, pow_add]
  have pw : (ρ ^ w)⁻¹ * ρ ^ w = 1 := inv_mul_cancel₀ (pow_ne_zero _ ρ0.ne')
  calc exp A * ‖a‖ ^ w * (ρ ^ w)⁻¹ * (ρ ^ w * ρ ^ m) * (1 - ρ)⁻¹ = exp A * ‖a‖ ^ w * ((ρ ^ w)⁻¹ * ρ ^ w) * ρ ^ m * (1 - ρ)⁻¹ := by ring
    _ = exp A * ρ ^ m * (1 - ρ)⁻¹ * ‖a‖ ^ w := by rw [pw]; ring

/-! ### The estimates -/

/-- The estimates for every auxiliary polynomial with `ord_0 Z ≤ N/2`. The constant `c` depends only on the symbols; `C_Z = c d`. Uses: none. -/
theorem estimates (hS : PrimeSet S) (D : MvPolynomial S E) (hD : D.coeff 0 = 1) (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (τ : E →+* ℂ) {α : E} (nz : α ≠ 0) (disc : ‖τ α‖ < 1) {ε : ℝ} (ε0 : 0 < ε) (small : 3 * Module.finrank ℚ E * ε < -log ‖τ α‖) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {p₀ : ℕ} (s : Scheme S p₀) (δ : ℝ), 0 < δ → ∀ d : ℕ → ℕ, Subpower s.m d → ∀ η : ℝ, 0 < η → ∀ᶠ H in atTop,
      ∀ {D₀ : ℕ} (C : SectionBasis B (s.m H) D₀) (P : MvPolynomial (Fin C.R) (Polynomial ℤ)), IsAuxiliary C H (d H) ε P →
        let N := ⌊exp (upperCut H (s.m H) δ)⌋₊
        let g := sectionSeries C (lowerCut H (s.m H)) τ
        (composite P g).order ≤ ((N / 2 : ℕ) : ℕ∞) →
        Estimates τ (s.m H) N (-log ‖τ α‖) ε η (c * d H) (τ α) (fun i => PowerSeries.coeff i (composite P g))
          (evaluate P (τ α) fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) := by
  have a0 : 0 < ‖τ α‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr nz)
  obtain ⟨κ, hκ⟩ : ∃ k : ℝ, k = -log ‖τ α‖ := ⟨_, rfl⟩
  have aκ : ‖τ α‖ = exp (-κ) := by rw [hκ, neg_neg, exp_log a0]
  have card : (nEmb E : ℝ) = Module.finrank ℚ E := by rw [nEmb, ← AlgHom.card ℚ E ℂ]
  have e1 : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  rw [← hκ] at small ⊢
  obtain ⟨w⟩ := model D hD B clear
  obtain ⟨a, K, apos, K0, price⟩ := prices w hS
  have log2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨3 * K / log 2 + 1, by positivity, fun {p₀} s δ δ0 d sub η η0 => ?_⟩
  obtain ⟨e, he⟩ : ∃ x : ℝ, x = Module.finrank ℚ E := ⟨_, rfl⟩
  rw [← he] at card e1 small
  have κ0 : 0 < κ := lt_of_lt_of_le (by positivity) small.le
  -- the auxiliary `η₁`
  obtain ⟨y, hy⟩ : ∃ x : ℝ, x = min (η / (3 * e)) (κ / (9 * e)) := ⟨_, rfl⟩
  have e0 : 0 < e := zero_lt_one.trans_le e1
  have y0 : 0 < y := by rw [hy]; exact lt_min (by positivity) (by positivity)
  have y1 : 3 * (e * y) ≤ η := by
    have h := (le_div_iff₀ (by positivity : 0 < 3 * e)).mp (hy.trans_le (min_le_left _ _))
    linarith
  have y2 : 9 * (e * y) ≤ κ := by
    have h := (le_div_iff₀ (by positivity : 0 < 9 * e)).mp (hy.trans_le (min_le_right _ _))
    linarith
  have ey : y ≤ e * y := le_mul_of_one_le_left y0.le e1
  have small' : 3 * (e * ε) < κ := by linarith
  have eε : ε ≤ e * ε := le_mul_of_one_le_left ε0.le e1
  have yκ : y < κ := by linarith
  obtain ⟨ϑ, hϑ⟩ : ∃ x : ℝ, x = min η (1 / 2) := ⟨_, rfl⟩
  have ϑ0 : 0 < ϑ := by rw [hϑ]; exact lt_min η0 (by norm_num)
  have ϑη : ϑ ≤ η := hϑ.trans_le (min_le_left _ _)
  have ϑ2 : ϑ ≤ 1 / 2 := hϑ.trans_le (min_le_right _ _)
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = (1 - exp (-(κ - y)))⁻¹ := ⟨_, rfl⟩
  have up1 := tendsto_exp_atTop.comp (s.grow.const_mul_atTop y0)
  have up2 := tendsto_exp_atTop.comp (s.grow.const_mul_atTop (show 0 < κ - e * ε - (e * y + 2 * y) by linarith))
  filter_upwards [s.limits 1 δ0, squareBelow s, s.grow.eventually (eventually_ge_atTop 16), priceScale s δ0 K0 y0 (s.costSmall (Fintype.card ι)) sub,
    up1.eventually (eventually_ge_atTop T), up2.eventually (eventually_ge_atTop (T * ϑ⁻¹))] with H lim sq big pr g1 g2
  intro D₀ C P aux N g ord
  -- sizes of `m` and `N`
  have HN : H ≤ N := (limitBounds lim).1
  have N0 : 0 < N := lim.hh.trans_le HN
  have m0 : (0 : ℝ) ≤ s.m H := Nat.cast_nonneg _
  have mN : 16 * (s.m H : ℝ) ≤ N := by
    refine (mul_le_mul_of_nonneg_right big m0).trans ?_
    rw [← pow_two]
    exact_mod_cast sq.trans HN
  have NR : (0 : ℝ) < N := Nat.cast_pos.mpr N0
  have cnt : C.R ≤ cost S (s.m H) (Fintype.card ι) :=
    C.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
  have excess (i : ℕ) (hi : N ≤ i) : overhead K H C.R (d H) i ≤ y * (s.m H) * i / N := pr _ cnt _ le_rfl i hi
  have overN : overhead K H C.R (d H) N ≤ y * s.m H := by
    have h := excess N le_rfl
    rwa [mul_div_cancel_right₀ _ NR.ne'] at h
  -- `Z` as a list of monomials
  have bx := box aux
  have coe (i : ℕ) : PowerSeries.coeff i (composite P g) =
      series C H τ (fun j : ↥(terms P H) => j.val.2) (fun j => j.val.1) (fun j => (P.coeff j.val.1).coeff j.val.2) i :=
    congrArg (PowerSeries.coeff i) (composite_eq P aux.degree_z g)
  have mult (i : ℕ) (h : PowerSeries.coeff i (composite P g) ≠ 0) : s.m H ∣ i := by
    rw [coe] at h
    exact multiple _ _ (gradeG hS C _ τ) _ _ _ bx.aligned i h
  have point (i : ℕ) (hi : i ≤ N) := bx.point apos K0 price overN τ i hi
  have far (i : ℕ) := (bx.point apos K0 price (le_refl (overhead K H C.R (d H) i)) τ i le_rfl).1
  simp_rw [← coe] at point far
  -- the value
  have val : HasSum (fun i => PowerSeries.coeff i (composite P g) * τ α ^ i) (evaluate P (τ α) fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) := by
    obtain ⟨G, -, unif⟩ := w.uniform hS τ α disc
    rw [evaluate_eq P aux.degree_z]
    have rep (j : Fin C.R) : Represents (τ α) (g j) (∑' n, PowerSeries.coeff n (g j) * τ α ^ n) := by
      have sm : Summable fun n => ‖PowerSeries.coeff n (g j) * τ α ^ n‖ := by
        refine ((unif C (lowerCut H (s.m H)) j).1).congr fun n => ?_
        change _ = ‖PowerSeries.coeff n (PowerSeries.mk fun k => τ (cut (cols C) (lowerCut H (s.m H)) k j)) * τ α ^ n‖
        rw [PowerSeries.coeff_mk]
        rfl
      exact ⟨sm, sm.of_norm.hasSum⟩
    refine (plugSum g _ rep _ _ _).congr_fun fun n => ?_
    rw [composite_eq P aux.degree_z g]
  -- the order
  have ne : composite P g ≠ 0 := fun h => by
    rw [PowerSeries.order_eq_top.mpr h, top_le_iff] at ord
    exact ENat.natCast_ne_top _ ord
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (composite P g).order.toNat := ⟨_, rfl⟩
  have vN : v ≤ N / 2 := by
    rw [← PowerSeries.coe_toNat_order ne, ← hv] at ord
    exact_mod_cast ord
  have vN' : v ≤ N := vN.trans (Nat.div_le_self _ _)
  have zv : PowerSeries.coeff v (composite P g) ≠ 0 := hv ▸ PowerSeries.coeff_order ne
  have below (i : ℕ) (hi : i < v) : PowerSeries.coeff i (composite P g) = 0 := PowerSeries.coeff_of_lt_order_toNat i (hv ▸ hi)
  have isol (i : ℕ) (hi : i < v + s.m H) (ni : i ≠ v) : PowerSeries.coeff i (composite P g) = 0 := by
    by_contra h
    have vi : v ≤ i := le_of_not_gt fun l => h (below i l)
    have f := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne vi (Ne.symm ni))) (Nat.dvd_sub (mult i h) (mult v zv))
    omega
  -- the lower bound for the first coefficient
  have low : exp (-(((e - 1) * ε + e * y) * s.m H)) ≤ ‖PowerSeries.coeff v (composite P g)‖ := by
    refine le_trans (exp_le_exp.mpr (le_of_eq ?_)) ((point v vN').2 zv)
    rw [card]
    ring
  -- the terms after the first
  have next (j : ℕ) : ‖PowerSeries.coeff (v + j) (composite P g)‖ ≤ exp ((ε + y) * s.m H + y * j) := by
    have j0 : (0 : ℝ) ≤ y * j := mul_nonneg y0.le (Nat.cast_nonneg _)
    have ym : 0 ≤ y * s.m H := mul_nonneg y0.le m0
    rcases le_total (v + j) N with h | h
    · exact (point _ h).1.trans (exp_le_exp.mpr (by linarith))
    · refine (far (v + j)).trans (exp_le_exp.mpr ?_)
      have o := excess (v + j) h
      have ratio : y * (s.m H) * ((v + j : ℕ) : ℝ) / N ≤ y * s.m H + y * j := by
        rw [div_le_iff₀ NR, Nat.cast_add]
        have p1 : (v : ℝ) ≤ N := Nat.cast_le.mpr vN'
        have p2 := mul_le_mul_of_nonneg_left p1 ym
        have p3 := mul_le_mul_of_nonneg_left (show (s.m H : ℝ) ≤ N by linarith) j0
        linarith
      linarith
  have rest := tail aκ yκ val isol next
  rw [← hT] at rest
  have shift : (ε + y) * (s.m H : ℝ) - (κ - y) * s.m H = -((κ - ε - 2 * y) * s.m H) := by ring
  rw [shift] at rest
  have g1' : T ≤ exp (y * s.m H) := g1
  have g2' : T ≤ exp ((κ - e * ε - (e * y + 2 * y)) * s.m H) * ϑ := by
    have h : T * ϑ⁻¹ ≤ exp ((κ - e * ε - (e * y + 2 * y)) * s.m H) := g2
    rwa [← div_eq_mul_inv, div_le_iff₀ ϑ0] at h
  have r1 : ‖evaluate P (τ α) (fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) / τ α ^ v - PowerSeries.coeff v (composite P g)‖ ≤
      exp (-((κ - ε - η) * s.m H)) := by
    refine rest.trans ((mul_le_mul_of_nonneg_left g1' (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    have h := mul_le_mul_of_nonneg_right (show 3 * y ≤ η by linarith) m0
    linarith
  have r2 : ‖evaluate P (τ α) (fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) / τ α ^ v - PowerSeries.coeff v (composite P g)‖ ≤
      ϑ * ‖PowerSeries.coeff v (composite P g)‖ := by
    refine rest.trans ((mul_le_mul_of_nonneg_left g2' (exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (congrArg exp ?_)) low) ϑ0.le
    ring
  have half : ‖τ α‖ ^ v * ‖PowerSeries.coeff v (composite P g)‖ / 2 ≤ ‖evaluate P (τ α) fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n‖ := by
    have t := norm_sub_norm_le (PowerSeries.coeff v (composite P g)) (evaluate P (τ α) (fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) / τ α ^ v)
    rw [norm_sub_rev] at t
    have q := mul_le_mul_of_nonneg_right ϑ2 (norm_nonneg (PowerSeries.coeff v (composite P g)))
    have u : ‖PowerSeries.coeff v (composite P g)‖ / 2 ≤ ‖evaluate P (τ α) (fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) / τ α ^ v‖ := by linarith
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos a0 v)] at u
    linarith
  have last : exp (-((κ + 1) * N)) ≤ ‖evaluate P (τ α) fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n‖ := by
    refine (finalLoss (b := (e - 1) * ε + e * y) κ0 (by linarith) mN vN N0 ‖τ α‖ aκ).trans (le_trans ?_ half)
    have h := mul_le_mul_of_nonneg_right low (pow_nonneg a0.le v)
    linarith
  refine ⟨mult, ?_, fun i => ?_, val, v, vN, ⟨zv, below⟩, ?_, r1, r2.trans (mul_le_mul_of_nonneg_right ϑη (norm_nonneg _)), half, last⟩
  · obtain ⟨D_Z, pos, size, all⟩ := bx.through apos K0 price overN
    have le : y * (s.m H : ℝ) ≤ η * s.m H := mul_le_mul_of_nonneg_right (by linarith) m0
    refine ⟨D_Z, pos, ((log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mpr size).trans le, fun i hi => ?_⟩
    refine ⟨_, (transfer C (lowerCut H (s.m H)) τ _ _ _ i).trans (coe i).symm, fun σ => ?_, ?_⟩
    · refine (upper σ (all i hi) pos).trans (exp_le_exp.mpr ?_)
      linarith
    · obtain ⟨x, hx, -⟩ := all i hi
      rw [← hx]
      exact NumberField.RingOfIntegers.isIntegral_coe x
  · refine (far i).trans (exp_le_exp.mpr ?_)
    have h := overhead_le K0 H C.R (d H) N i
    have le : y * (s.m H : ℝ) ≤ η * s.m H := mul_le_mul_of_nonneg_right (by linarith) m0
    linarith
  · rw [← he]
    refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) low
    exact mul_le_mul_of_nonneg_right (by linarith) m0

/-- **Article I, Section 14, "The first coefficient".** Let `B_1, …, B_t` be symbols over a number field `E` with a common presentation `B_i = N_i/D`, `D(0) = 1`, and independent classes modulo polynomials.
Let `α ∈ E`, `0 < |α| < 1`, `κ = -log|α|`, `0 < ε < κ/(3e)`, `e = [E : ℚ]`. For small `δ`, the moduli `m = s.m H` of Lemma 14.2, `d = m^{o(1)}` and every `η > 0`: for all large `H` there are section
columns such that, for every nonzero polynomial `P` of the construction, `Z(z) = P(z, g(z))` has the `Estimates` at `α`. Uses: input (b), only for `w ≤ N/2` (Lemma 14.3). -/
theorem first_coefficient [ExternalInput.Logarithms] (hS : PrimeSet S) {p₀ : ℕ} (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N) (ind : IndependentClasses B)
    (τ : E →+* ℂ) {α : E} (nz : α ≠ 0) (disc : ‖τ α‖ < 1) {ε : ℝ} (ε0 : 0 < ε) (small : 3 * Module.finrank ℚ E * ε < -log ‖τ α‖) :
    ∃ (δ₀ c : ℝ) (D₀ : ℕ), 0 < δ₀ ∧ 0 ≤ c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ s : Scheme S p₀, ∀ d : ℕ → ℕ, Subpower s.m d → ∀ η : ℝ, 0 < η → ∀ᶠ H in atTop,
      ∃ C : SectionBasis B (s.m H) D₀, ∀ P : MvPolynomial (Fin C.R) (Polynomial ℤ), IsAuxiliary C H (d H) ε P →
        let g := sectionSeries C (lowerCut H (s.m H)) τ
        Estimates τ (s.m H) ⌊exp (upperCut H (s.m H) δ)⌋₊ (-log ‖τ α‖) ε η (c * d H) (τ α) (fun i => PowerSeries.coeff i (composite P g))
          (evaluate P (τ α) fun j => ∑' n, PowerSeries.coeff n (g j) * τ α ^ n) := by
  obtain ⟨δ₀, D₀, pos, contact⟩ := CandidateI.Printed.sparse_contact (p₀ := p₀) hS D hD clear ind
  obtain ⟨c, c0, est⟩ := estimates hS D hD clear τ nz disc ε0 small
  refine ⟨δ₀, c, D₀, pos, c0, fun δ δ0 le s d sub η η0 => ?_⟩
  filter_upwards [contact δ δ0 le s d sub, est s δ δ0 d sub η η0] with H h est
  obtain ⟨C, hC⟩ := h
  have inj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℂ)) := Polynomial.map_injective _ Int.cast_injective
  refine ⟨C, fun P aux => est C P aux (hC τ _ ?_ (fun ν => ?_) ?_)⟩
  · exact fun h => aux.nonzero (MvPolynomial.map_injective _ inj (by rw [h, map_zero]))
  · rw [MvPolynomial.coeff_map]
    exact Polynomial.natDegree_map_le.trans (aux.degree_z ν)
  · exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans aux.degree_Y

end
end CandidateI.Text.FirstCoefficient
