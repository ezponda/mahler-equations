import ArticleOne.I4DispersaMeasure
import CandidateI.Thin.FinalClose

/-!
# Corollary `sp:finite` of Article I: the values at a contracting place

Article I, `papers/I/sparse.tex`, Corollary `sp:finite`. The stable proof of Theorem `sp:t`
(`I4Base.First.scaleFree`, `I4Base.First.noRelation`, `I4Base.First.measure`) is written for a
complex embedding `τ : E →+* ℂ`. The contact step (`Model.degreeContact`) and the counting step
(`Boxes.eventualExact`) do not contain `τ`. These modules prove the remaining steps for a ring
homomorphism `τ : E →+* F` into any complete normed field that satisfies `LocalAt τ`: bounds from
above and below for integral elements in terms of the house, and `|m| ≥ 1/m` for integers `m > 0`.
`LocalAt` holds at every complex embedding and, for the normalized absolute value, at every finite
place (`localAt_of_localNorm`).

This file: `LocalAt`, the bounds with a denominator, and the values `value`, `xi` with
`Evaluated` (absolute convergence, a bound uniform in the modulus, and `ξ = τ(τ_i) + J g(α)`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.SparsePlace
open ArticleI I4Dispersa I4Base.Reduction I4Base.First Finset Real Filter NumberField
open MvPowerSeries (coeff)
open scoped Classical

/-! ### The place -/

/-- The properties of the absolute value `‖τ(·)‖` on a number field used in the proof. -/
structure LocalAt {E F : Type} [Field E] [NumberField E] [NormedField F] (τ : E →+* F) : Prop where
  upper : ∀ (x : E) (L : ℝ), 0 ≤ L → IntegralHouse x L → ‖τ x‖ ≤ exp L
  nat_lower : ∀ m : ℕ, 0 < m → (m : ℝ)⁻¹ ≤ ‖(m : F)‖
  lower : ∀ (x : E) (L : ℝ), 0 ≤ L → IntegralHouse x L → x ≠ 0 →
    exp (-(nEmb E * L)) ≤ ‖τ x‖

theorem nEmb_eq (E : Type) [Field E] [NumberField E] : nEmb E = Module.finrank ℚ E :=
  AlgHom.card ℚ E ℂ

/-- `LocalAt` on every number field in `K`, from `LocalNorm`. -/
theorem localAt_of_localNorm {F : Type} [NormedField F] {φ : K →+* F}
    (h : Thin.Final.LocalNorm φ) (E : IntermediateField ℚ K) [NumberField E] :
    LocalAt (φ.comp (algebraMap E K)) := by
  have hs (x : E) (L : ℝ) (hx : IntegralHouse x L) : IsIntegral ℤ x ∧ house x ≤ exp L := by
    obtain ⟨y, rfl, b⟩ := hx
    exact ⟨y.isIntegral_coe, Thin.Final.house_le_of (exp_pos _).le fun σ => b σ.toRatAlgHom⟩
  refine ⟨fun x L hL hx => ?_, h.nat_lower, fun x L hL hx nz => ?_⟩
  · obtain ⟨i, b⟩ := hs x L hx
    exact (h.integral_le E x i).trans (max_le (one_le_exp hL) b)
  · obtain ⟨-, b⟩ := hs x L hx
    obtain ⟨y, rfl, -⟩ := hx
    refine le_trans (exp_le_exp.mpr ?_) (h.liou E y nz)
    rw [nEmb_eq]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (max_le hL ?_) (Nat.cast_nonneg _))
    rcases (house_nonneg (y : E)).eq_or_lt with z | z
    · rw [← z, log_zero]
      exact hL
    · exact (log_le_iff_le_exp z).mpr b

section Local
variable {E F : Type} [Field E] [NumberField E] [NormedField F] {τ : E →+* F}

/-- The bounds for `x` from an integral multiple `D x`. -/
theorem LocalAt.cleared (l : LocalAt τ) {D : ℕ} {x : E} {L T : ℝ} (hL : 0 ≤ L) (dp : 0 < D)
    (dT : (D : ℝ) ≤ exp T) (h : IntegralHouse ((D : E) * x) L) :
    ‖τ x‖ ≤ exp (L + T) ∧ (x ≠ 0 → exp (-(nEmb E * L + T)) ≤ ‖τ x‖) := by
  have dr : (0 : ℝ) < D := by exact_mod_cast dp
  have e : ‖τ ((D : E) * x)‖ = ‖(D : F)‖ * ‖τ x‖ := by rw [map_mul, map_natCast, norm_mul]
  have n1 := l.nat_lower D dp
  have n2 : ‖(D : F)‖ ≤ D := by simpa using Nat.norm_cast_le (α := F) D
  constructor
  · have u := l.upper _ L hL h
    rw [e] at u
    calc ‖τ x‖ = D * ((D : ℝ)⁻¹ * ‖τ x‖) := by field_simp
      _ ≤ D * exp L := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right n1 (norm_nonneg _)).trans u) dr.le
      _ ≤ exp T * exp L := mul_le_mul_of_nonneg_right dT (exp_pos _).le
      _ = exp (L + T) := by rw [← exp_add, add_comm]
  · intro nz
    have w := l.lower _ L hL h (mul_ne_zero (Nat.cast_ne_zero.mpr dp.ne') nz)
    rw [e] at w
    have t := w.trans (mul_le_mul_of_nonneg_right (n2.trans dT) (norm_nonneg _))
    rw [neg_add, exp_add, exp_neg T, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact t.trans_eq (mul_comm _ _)

end Local

/-! ### The values -/

section Values
variable {E J F : Type} [Field E] [NumberField E] [Fintype J] [NormedField F]
  {S : Alphabet} {B : J → MvPowerSeries S E} {m d : ℕ}

/-- The terms of the truncated series of the symbols `B` at `τ α`. -/
def term (B : J → MvPowerSeries S E) (U : ℝ) (τ : E →+* F) (α : E) (i : J) (n : ℕ) : F :=
  τ (cut B U n i) * τ α ^ n

/-- The value of the truncated series. -/
def value (B : J → MvPowerSeries S E) (U : ℝ) (τ : E →+* F) (α : E) (i : J) : F :=
  ∑' n, term B U τ α i n

/-- `ξ_i = β_i + F_{B_i}(α)` at the place `τ`. -/
def xi (B : J → MvPowerSeries S E) (τ : E →+* F) (α : E) (β : J → E) (i : J) : F :=
  τ (β i) + ∑' x, τ (coeff x (B i)) * τ α ^ index S x

/-- The local size `(2+n)^{O(1)}` of the coefficients. -/
theorem growth (w : Model B) (hs : PrimeSet S) {τ : E →+* F} (l : LocalAt τ) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ i x, ‖τ (coeff x (B i))‖ ≤ C * (index S x : ℝ) ^ k := by
  obtain ⟨u, C, cp, h⟩ := presentation w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2)
  have C0 : 0 < C := zero_lt_one.trans_le cp
  have a1 : (1 : ℝ) ≤ (w.a : ℝ) ^ u := one_le_pow₀ (by exact_mod_cast w.ha)
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = C * (w.a : ℝ) ^ u := ⟨_, rfl⟩
  have M1 : 1 ≤ M := eM ▸ one_le_mul_of_one_le_of_one_le cp a1
  have M0 : 0 ≤ M := zero_le_one.trans M1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  refine ⟨M, k, M1, fun i x => ?_⟩
  have v := (h i (size x + 1) x (Nat.lt_succ_self _)).intoSized w.ha
  rw [map_mul, map_pow, map_pow, map_natCast, ← MvPowerSeries.coeff_map, w.link] at v
  obtain ⟨y, ey, b⟩ := v
  have ih : IntegralHouse ((((w.a ^ u) ^ (size x + 1) : ℕ) : E) * coeff x (B i))
      ((size x + 1 : ℕ) * log C) := by
    refine ⟨y, ?_, fun σ => ?_⟩
    · rw [Nat.cast_pow, Nat.cast_pow]
      exact ey.symm
    · rw [exp_nat_mul, exp_log C0]
      exact b σ
  have t := (l.cleared (T := (size x + 1 : ℕ) * log ((w.a : ℝ) ^ u))
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg cp)) (pow_pos (pow_pos w.ha _) _) (by
      rw [exp_nat_mul, exp_log (zero_lt_one.trans_le a1)]
      push_cast
      exact le_rfl) ih).1
  rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log C0, exp_log (zero_lt_one.trans_le a1),
    ← mul_pow, ← eM] at t
  refine t.trans ?_
  rw [pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ M0
  refine (pow_le_pow_left₀ M0 hk.le (size x)).trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast sizeBound hs x) _

theorem absolute (w : Model B) (hs : PrimeSet S) {τ : E →+* F} (l : LocalAt τ) {α : E}
    (inside : ‖τ α‖ < 1) (U : ℝ) (i : J) : Summable (fun n => ‖term B U τ α i n‖) := by
  obtain ⟨C, k, c, t⟩ := growth w hs l
  have sm := (summable_pow_mul_geometric_of_norm_lt_one k
    (r := ‖τ α‖) (by simpa using inside)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) sm
  unfold term
  rw [norm_mul, norm_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases e : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · obtain ⟨x, rfl, hx⟩ := e
    rw [cut_at hs _ x hx]
    exact t i x
  · simp only [cut, e, ite_false, Pi.zero_apply, map_zero, norm_zero]
    positivity

omit [NumberField E] in
theorem dominates (hs : PrimeSet S) (P : SectionBasis B m d) (U : ℝ) (τ : E →+* F) (α : E)
    (j : Fin P.R) (n : ℕ) : ‖term (cols P) U τ α j n‖ ≤ ‖term B 0 τ α (P.src j) n‖ := by
  unfold term cut
  by_cases h : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · rw [ite_eq_left h]
    obtain ⟨x, hx, _⟩ := h
    have v : ∃ a, index S a = n ∧ 0 ≤ weight (primes S) a := ⟨x, hx, nonnegWeight hs x⟩
    rw [ite_eq_left v]
    simp only [cols, sections, part, Function.comp_apply, MvPowerSeries.coeff_apply]
    split
    · exact le_rfl
    · rw [map_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  · rw [ite_eq_right h, Pi.zero_apply, map_zero, zero_mul, norm_zero]
    exact norm_nonneg _

omit [NumberField E] [Fintype J] in
theorem atIndex (hs : PrimeSet S) (τ : E →+* F) (α : E) (i : J) (x : S →₀ ℕ) :
    term B 0 τ α i (index S x) = τ (coeff x (B i)) * τ α ^ index S x := by
  rw [term, cut_at hs _ x (nonnegWeight hs x)]

omit [NumberField E] [Fintype J] in
theorem full (hs : PrimeSet S) (τ : E →+* F) (α : E) (β : J → E) (i : J) :
    xi B τ α β i = τ (β i) + value B 0 τ α i := by
  unfold xi value
  simp_rw [← atIndex (B := B) hs τ α i]
  congr 1
  refine (indexInj hs).tsum_eq fun n h => ?_
  by_contra v
  have t : ¬∃ x, index S x = n ∧ 0 ≤ weight (primes S) x := fun ⟨x, e, _⟩ => v ⟨x, e⟩
  exact h (by simp [term, cut, t])

omit [NumberField E] [Fintype J] in
theorem cutSplit (hs : PrimeSet S) (U : ℝ) (τ : E →+* F) (α : E) (i : J) (n : ℕ) :
    term B 0 τ α i n - term B U τ α i n =
      if n < ⌈exp U⌉₊ then term B 0 τ α i n else 0 := by
  by_cases v : ∃ x, index S x = n
  · obtain ⟨x, rfl⟩ := v
    have e : index S x < ⌈exp U⌉₊ ↔ weight (primes S) x < U := by
      rw [Nat.lt_ceil, ← logIndex hs, Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr (indexPos hs x))]
    by_cases h : U ≤ weight (primes S) x
    · rw [ite_eq_right (mt e.mp (not_lt.mpr h)), term, term, cut_at hs _ x h,
        cut_at hs _ x (nonnegWeight hs x), sub_self]
    · have t : ¬∃ y, index S y = index S x ∧ U ≤ weight (primes S) y := by
        rintro ⟨y, f, b⟩
        exact h ((indexInj hs f) ▸ b)
      rw [ite_eq_left (e.mpr (lt_of_not_ge h))]
      have z : term B U τ α i (index S x) = 0 := by simp [term, cut, t]
      rw [z, sub_zero]
  · have t (r : ℝ) : ¬∃ x, index S x = n ∧ r ≤ weight (primes S) x :=
      fun ⟨x, e, _⟩ => v ⟨x, e⟩
    simp [term, cut, t]

/-- The sections converge, with a bound that does not depend on the modulus. -/
theorem uniform (w : Model B) (hs : PrimeSet S) {τ : E →+* F} (l : LocalAt τ) {α : E}
    (inside : ‖τ α‖ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m d} (P : SectionBasis B m d) (U : ℝ) (j : Fin P.R),
      Summable (fun n => ‖term (cols P) U τ α j n‖) ∧ ‖value (cols P) U τ α j‖ ≤ C := by
  let f := fun i => ∑' n, ‖term B 0 τ α i n‖
  have p (i) : 0 ≤ f i := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨∑ i, f i, sum_nonneg (fun i _ => p i), fun P U j => ?_⟩
  have a := absolute w hs l inside 0 (P.src j)
  have b := dominates hs P U τ α j
  have z := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b a
  exact ⟨z, (norm_tsum_le_tsum_norm z).trans ((z.tsum_le_tsum b a).trans
    (single_le_sum (f := f) (fun i _ => p i) (mem_univ _)))⟩

variable [CompleteSpace F]

theorem split (w : Model B) (hs : PrimeSet S) (U : ℝ) {τ : E →+* F} (l : LocalAt τ) {α : E}
    (inside : ‖τ α‖ < 1) (β : J → E) (i : J) :
    xi B τ α β i = τ (shift B U α β i) + value B U τ α i := by
  have e := (absolute w hs l inside 0 i).of_norm.tsum_sub (absolute w hs l inside U i).of_norm
  simp_rw [cutSplit hs] at e
  rw [tsum_eq_sum (s := range ⌈exp U⌉₊) (fun n h => ite_eq_right (mt mem_range.mpr h)),
    sum_congr rfl (fun n h => ite_eq_left (mem_range.mp h))] at e
  rw [full hs, shift, map_add, map_sum]
  simp only [map_mul, map_pow]
  unfold value
  unfold term at *
  rw [add_assoc, e, sub_add_cancel]

/-- `ξ = τ + J g(α)` at the place. -/
theorem identity (w : Model B) (hs : PrimeSet S) (P : SectionBasis B m d)
    {U M : ℝ} (hm : 0 ≤ M) (hM : ∀ i, Real.log (primes S i) ≤ M)
    (small : (cost S m d : ℝ) * M < U) {τ : E →+* F} (l : LocalAt τ) {α : E}
    (inside : ‖τ α‖ < 1) (β : J → E) (i : J) :
    xi B τ α β i = τ (shift B U α β i) + ∑ j, τ (P.J i j) * value (cols P) U τ α j := by
  obtain ⟨_, _, a⟩ := uniform w hs l inside
  rw [split w hs U l inside]
  congr 1
  have t (n : ℕ) : term B U τ α i n = ∑ j, τ (P.J i j) * term (cols P) U τ α j n := by
    unfold term cols
    rw [P.cut_eq hs hm hM small, map_sum, sum_mul]
    simp [map_mul, mul_assoc]
  unfold value
  simp_rw [t, ← tsum_mul_left]
  exact Summable.tsum_finsetSum (fun j _ => (a P U j).1.of_norm.mul_left _)

/-- Convergence and size of the sections, and the affine change, at the place. -/
def Evaluated (P : SectionBasis B m d) (U : ℝ) (τ : E →+* F) (α : E) (β : J → E) (G : ℝ) : Prop :=
  (∀ j, Summable (fun n => ‖term (cols P) U τ α j n‖) ∧ ‖value (cols P) U τ α j‖ ≤ G) ∧
  ∀ i, xi B τ α β i = τ (shift B U α β i) + ∑ j, τ (P.J i j) * value (cols P) U τ α j

theorem evaluated {p₀ : ℕ} (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀) {τ : E →+* F}
    (l : LocalAt τ) {α : E} (inside : ‖τ α‖ < 1) (β : J → E) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ H in atTop, ∀ P : SectionBasis B (s.m H) w.d,
      Evaluated P (lowerCut H (s.m H)) τ α β G := by
  obtain ⟨G, g, b⟩ := uniform w hs l inside
  let M := ∑ i : S, log (primes S i)
  have nn (i : S) : 0 ≤ log (primes S i) :=
    log_nonneg (by exact_mod_cast (hs i i.property).one_lt.le)
  have hm : 0 ≤ M := sum_nonneg (fun i _ => nn i)
  have hM (i : S) : log (primes S i) ≤ M :=
    single_le_sum (f := fun i : S => log (primes S i)) (fun i _ => nn i) (mem_univ i)
  refine ⟨G, g, ?_⟩
  filter_upwards [s.cutSmall w.d M] with H h P
  exact ⟨b P _, identity w hs P hm hM h l inside β⟩

end Values
end CandidateI.SparsePlace
