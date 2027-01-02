import CandidateI.Thin.FinalPrefix
import CandidateI.Thin.FinalShare
import ArticleOne.I4ContactoPrefixHouse
import ArticleOne.I4DescensoSpecialization

/-!
# Theorem `thin` of Article I: the arithmetic data of Lemma `thintransfer`

Article I, `papers/I/thin.tex`, Lemma `thintransfer`: the point (`E ⊃ E₀`, `a_α`), the truncated
series over `E` with their denominators, houses and growth, and the values of the prefixes.

* `field_exists`: one number field `E ⊃ E₀` containing `α` and any finite set of constants.
* `tail_data`: the tails over `E`; the denominators and houses of the coefficients of index `< R`
  are at most `exp(K_T log H)`, and the coefficients grow polynomially at the place.
* `prefix_data`: the values `τ` of the prefixes, with `ξ - τ` the value of the tail, and a common
  denominator and houses at most `exp(δ H)`.
* `CountShape`: the first count of Lemma `shortmultiple`, for any values `τ` with these bounds.
* `seriesShape_of_count`: `SeriesShape` from `CountShape`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

/-! ### The field -/

theorem field_exists (E₀ : IntermediateField ℚ K) [NumberField E₀] (s : Constants) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧ (s : Set K) ⊆ E := by
  let L := IntermediateField.adjoin ℚ (s : Set K)
  have fin : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    fun x _ => (isIntegral_algebraMap_iff (R := ℚ)).mp
      (mem_algebraicClosure_iff.mp x.property).isIntegral
  have : FiniteDimensional ℚ ↥(E₀ ⊔ L) := inferInstance
  exact ⟨E₀ ⊔ L, ⟨⟩, le_sup_left, (IntermediateField.subset_adjoin ℚ _).trans
    (show (L : Set K) ⊆ _ from fun x hx => (le_sup_right : L ≤ E₀ ⊔ L) hx)⟩

section House
variable {E : IntermediateField ℚ K} [NumberField E]

theorem house_le_conj {x : E} {X : ℝ} (h : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ ≤ X) : house x ≤ X := by
  have h' : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ X := fun σ => h σ.toRatAlgHom
  have X0 : 0 ≤ X := (norm_nonneg _).trans (h' (Classical.arbitrary _))
  rw [house, canonicalEmbedding.norm_le_iff]
  exact h'

theorem controlled_house {D : ℕ} {B : ℝ} {n : ℕ} {y : E} (h : controlled D B n y) :
    house ((D : E) ^ n * y) ≤ ((D : ℝ) * B) ^ n := by
  refine house_le_conj fun σ => ?_
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  exact mul_le_mul_of_nonneg_left (h.2 σ) (by positivity)

/-- A controlled element is bounded at every normalized place. -/
theorem controlled_place {F : Type} [NormedField F] {φ : K →+* F} (ln : LocalNorm φ) {D : ℕ}
    (hD : 0 < D) {B : ℝ} (hB : 1 ≤ B) {n : ℕ} {y : E} (h : controlled D B n y) :
    ‖resE φ E y‖ ≤ ((D : ℝ) ^ 2 * B) ^ n := by
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 := ln.integral_le E _ h.1
  have h2 : max 1 (house ((D : E) ^ n * y)) ≤ ((D : ℝ) * B) ^ n :=
    max_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le D1 hB)) (controlled_house h)
  have h3 := ln.nat_lower (D ^ n) (pow_pos hD n)
  have e : φ (((D : E) ^ n * y : E) : K) = ((D ^ n : ℕ) : F) * resE φ E y := by
    have : (((D : E) ^ n * y : E) : K) = ((D ^ n : ℕ) : K) * (y : K) := by push_cast; rfl
    rw [this, map_mul, map_natCast]
    rfl
  rw [e, norm_mul] at h1
  have p : (0 : ℝ) < ((D ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos hD n
  have h4 : (((D ^ n : ℕ) : ℝ))⁻¹ * ‖resE φ E y‖ ≤ ((D : ℝ) * B) ^ n :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (h1.trans h2)
  rw [inv_mul_le_iff₀ p] at h4
  refine h4.trans (le_of_eq ?_)
  push_cast
  rw [← mul_pow]
  congr 1
  ring

end House

/-! ### The tails over `E` -/

section Data
variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
  {B : Fin a ⊕ Fin r → L → RowRing S}

/-- The cost of the coefficient of index `n`. -/
def wt (k n : ℕ) : ℕ := k * (Nat.log 2 n + 1)

theorem wt_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : wt k m ≤ wt k n :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right h) 1)

theorem pow_wt {X : ℝ} (hX : 1 ≤ X) (k : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, X ^ wt k n ≤ 1 * (2 + (n : ℝ)) ^ e := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt X (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * (c * k), fun n => ?_⟩
  have h1 : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ (2 + (n : ℝ)) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
      have h' : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast h
      rw [pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc X ^ wt k n ≤ (2 ^ c) ^ wt k n := pow_le_pow_left₀ (by linarith) hc.le _
    _ = (2 ^ (Nat.log 2 n + 1)) ^ (c * k) := by
        rw [← pow_mul, ← pow_mul, wt]
        congr 1
        ring
    _ ≤ ((2 + (n : ℝ)) ^ 2) ^ (c * k) := pow_le_pow_left₀ (by positivity) h1 _
    _ = 1 * (2 + (n : ℝ)) ^ (2 * (c * k)) := by rw [one_mul, ← pow_mul]

/-- The cost at the end of the truncation is `O(log H)`. -/
theorem wt_scale (k : ℕ) {J : ℝ} (hJ : 1 ≤ J) : ∀ᶠ H : ℕ in atTop,
    ((wt k (⌊2 * J * (H : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤ 5 * k * Real.log H := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * J + 4) : ∀ᶠ x : ℝ in atTop, 2 * J + 4 ≤ x)] with H h
  have H4 : (4 : ℝ) ≤ H := by linarith
  have H0 : (0 : ℝ) < H := by linarith
  have fl : (⌊2 * J * (H : ℝ)⌋₊ : ℝ) ≤ 2 * J * H := Nat.floor_le (by positivity)
  have l2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have l4 : 2 * Real.log 2 ≤ Real.log H := by
    have := Real.log_le_log (by norm_num) H4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at this
  have hR : (((⌊2 * J * (H : ℝ)⌋₊ + 1 : ℕ)) : ℝ) ≤ (H : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have h1 : (Nat.log 2 (⌊2 * J * (H : ℝ)⌋₊ + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log H := by
    have h2 : 2 ^ Nat.log 2 (⌊2 * J * (H : ℝ)⌋₊ + 1) ≤ ⌊2 * J * (H : ℝ)⌋₊ + 1 :=
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have h3 : (2 : ℝ) ^ Nat.log 2 (⌊2 * J * (H : ℝ)⌋₊ + 1) ≤ (H : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast h2) hR
    have h4 := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h4
  have h5 : (Nat.log 2 (⌊2 * J * (H : ℝ)⌋₊ + 1) : ℝ) + 1 ≤ 5 * Real.log H := by nlinarith
  unfold wt
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) k)]

/-- **The tails over `E`.** -/
theorem tail_data (reg : ∀ j l, RegularOperator S (B j l)) :
    ∃ s : Constants, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
      ∃ (KT : ℝ) (e : ℕ), 0 ≤ KT ∧ ∀ J : ℝ, 1 ≤ J → ∀ᶠ H : ℕ in atTop,
        ∃ (y : Fin a ⊕ Fin r → E⟦X⟧) (QT : ℕ) (hT : ℝ),
          (∀ j, PowerSeries.map (algebraMap E K) (y j) = tail hs B H j) ∧
          1 ≤ QT ∧ Real.log QT ≤ KT * Real.log H ∧ 1 ≤ hT ∧ hT ≤ Real.exp (KT * Real.log H) ∧
          (∀ j, DenB QT 1 hT 0 (⌊2 * J * H⌋₊ + 1) (y j)) ∧
          ∀ (F : Type) [NormedField F] (φ : K →+* F), LocalNorm φ →
            ∀ j, PolyB (resE φ E) 1 e (y j) := by
  obtain ⟨s, k, gr⟩ := dilation_growth hs reg
  refine ⟨s, fun E _ sub => ?_⟩
  obtain ⟨D, X, hD, hX, lift⟩ := fieldWeights s E sub
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have X1 : 1 ≤ X := by linarith
  have DX : 1 ≤ (D : ℝ) * X := one_le_mul_of_one_le_of_one_le D1 X1
  obtain ⟨e, he⟩ := pow_wt (show 1 ≤ (D : ℝ) ^ 2 * X from
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ D1) X1) k
  have lDX : 0 ≤ Real.log ((D : ℝ) * X) := Real.log_nonneg DX
  have lD : Real.log D ≤ Real.log ((D : ℝ) * X) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) X1)
  refine ⟨5 * k * Real.log ((D : ℝ) * X), e, by positivity, fun J hJ => ?_⟩
  filter_upwards [wt_scale k hJ] with H hH
  have low : ∀ (j : Fin a ⊕ Fin r) (n : ℕ), ∃ y : E, (y : K) = PowerSeries.coeff n (tail hs B H j) ∧
      controlled D X (wt k n) y := by
    intro j n
    refine lift _ _ ?_
    rw [tail, tailB, PowerSeries.coeff_mk]
    exact gr j _ _ n (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  choose c hc ctl using low
  obtain ⟨W, eW⟩ : ∃ W : ℕ, W = wt k (⌊2 * J * (H : ℝ)⌋₊ + 1) := ⟨_, rfl⟩
  rw [← eW] at hH
  have up : (W : ℝ) * Real.log ((D : ℝ) * X) ≤
      5 * k * Real.log ((D : ℝ) * X) * Real.log H := by
    have := mul_le_mul_of_nonneg_right hH lDX
    calc _ ≤ _ := this
      _ = _ := by ring
  refine ⟨fun j => PowerSeries.mk (c j), D ^ W, ((D : ℝ) * X) ^ W, fun j => ?_,
    Nat.one_le_pow _ _ hD, ?_, one_le_pow₀ DX, ?_, fun j n hn => ?_, fun F _ φ ln j n => ?_⟩
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact congrArg _ (hc j n)
  · push_cast
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left lD (Nat.cast_nonneg _)).trans up
  · rw [← Real.exp_log (show 0 < ((D : ℝ) * X) ^ W from pow_pos (by linarith) _), Real.log_pow]
    exact Real.exp_le_exp.mpr up
  · have big := controlLarger hX (ctl j n) (wt_mono k hn.le)
    rw [← eW] at big
    rw [PowerSeries.coeff_mk, pow_one, pow_zero, mul_one, Nat.cast_pow]
    exact ⟨big.1, controlled_house big⟩
  · rw [PowerSeries.coeff_mk]
    exact (controlled_place ln hD X1 (ctl j n)).trans (he n)

/-! ### The values of the prefixes -/

/-- The value of a function minus the value of its rational prefix is the value of the tail. -/
theorem prefix_value {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K}
    {f t : Series} (hf : Summable fun n => ‖placeTerm φ (φ α) f n‖)
    (ht : Summable fun n => ‖placeTerm φ (φ α) t n‖) {D N : Polynomial K} (h0 : D.eval 0 ≠ 0)
    (hα : D.eval α ≠ 0) (eq : (D : Series) * (f - t) = (N : Series)) :
    (∑' n, placeTerm φ (φ α) f n) - φ (N.eval α / D.eval α) = ∑' n, placeTerm φ (φ α) t n := by
  have e : placeTerm φ (φ α) (f - t) = fun n => placeTerm φ (φ α) f n - placeTerm φ (φ α) t n := by
    funext n
    simp [placeTerm, sub_mul]
  have ab : Summable fun n => ‖placeTerm φ (φ α) (f - t) n‖ := by
    rw [e]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (hf.add ht)
  have s : HasSum (placeTerm φ (φ α) (f - t))
      ((∑' n, placeTerm φ (φ α) f n) - ∑' n, placeTerm φ (φ α) t n) := by
    rw [e]
    exact hf.of_norm.hasSum.sub ht.of_norm.hasSum
  have h := I4Descenso.Specialization.specializationIdentity φ (f := f - t) (N := N) (D := D) ⟨h0, eq⟩ s ab
  have nz : φ (D.eval α) ≠ 0 := (map_ne_zero φ).mpr hα
  rw [map_div₀, ← h, mul_div_cancel_left₀ _ nz]
  ring

/-- **The values of the prefixes**, with a common denominator and houses `≤ exp(δ H)`. -/
theorem prefix_data (reg : ∀ j l, RegularOperator S (B j l)) (α : K) :
    ∃ s : Constants, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
      ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), ‖φ α‖ < 1 → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ H : ℕ in atTop, ∃ (τ : Fin a ⊕ Fin r → E) (Qt : ℕ), 0 < Qt ∧ Real.log Qt ≤ δ * H ∧
          (∀ j, IsIntegral ℤ ((Qt : E) * τ j) ∧ house ((Qt : E) * τ j) ≤ Real.exp (δ * H)) ∧
          ∀ j, valXi hs B φ α j - resE φ E (τ j) =
            ∑' n, placeTerm φ (φ α) (tail hs B H j) n := by
  by_cases nt : ∃ (F : Type) (_ : NormedField F) (φ : K →+* F), ‖φ α‖ < 1
  · obtain ⟨F₀, _, φ₀, lt₀⟩ := nt
    obtain ⟨s, C, -, fr⟩ := prefix_fraction hs reg φ₀ lt₀
    refine ⟨s, fun E _ sub F _ _ φ lt δ hδ => ?_⟩
    obtain ⟨X, hX, ph⟩ := prefixHouse (I := Fin a ⊕ Fin r) (α := α) sub
    have lX : 0 ≤ Real.log X := Real.log_nonneg hX
    have hδ' : 0 < δ / (Real.log X + 1) := by positivity
    have ev := tendsto_natCast_atTop_atTop.eventually (fr.and (small_degree C hδ'))
    filter_upwards [ev] with H ⟨⟨m, hm, ⟨c⟩⟩, sm⟩
    obtain ⟨Q, hQ, hQX, hx⟩ := ph c
    choose x ex ix hxX using hx
    have hmδ : (m : ℝ) * Real.log X ≤ δ * H := by
      have h1 := sm m hm
      have h2 := mul_le_mul_of_nonneg_right h1 lX
      refine h2.trans ?_
      have h3 : δ / (Real.log X + 1) * H * Real.log X =
          δ * H * (Real.log X / (Real.log X + 1)) := by ring
      rw [h3]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    have Xm : X ^ m ≤ Real.exp (δ * H) := by
      rw [← Real.exp_log (show 0 < X ^ m from pow_pos (by linarith) _), Real.log_pow]
      exact Real.exp_le_exp.mpr hmδ
    have Q0 : (Q : E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have cancel : ∀ j, (Q : E) * ((Q : E)⁻¹ * x j) = x j := fun j => mul_inv_cancel_left₀ Q0 _
    refine ⟨fun j => (Q : E)⁻¹ * x j, Q, hQ, ?_, fun j => ?_, fun j => ?_⟩
    · rw [← Real.log_exp (δ * H)]
      exact Real.log_le_log (by exact_mod_cast hQ) (hQX.trans Xm)
    · rw [cancel]
      exact ⟨ix j, (house_le_conj (hxX j)).trans Xm⟩
    · obtain ⟨u, k, gr⟩ := dilation_growth hs reg
      have gt : LogGrowth (tail hs B H j) := ⟨u, k, fun t n h => by
        rw [tail, tailB, PowerSeries.coeff_mk]
        exact gr j _ t n h⟩
      have gf : LogGrowth (action hs (B j)) := growthSolution (action_solution hs (reg j))
      have val : ((((Q : E)⁻¹ * x j : E)) : K) = (c.N j).eval α / c.D.eval α := by
        have h1 : ((((Q : E)⁻¹ * x j : E)) : K) = ((Q : K))⁻¹ * (x j : K) := by push_cast; rfl
        rw [h1, ex j, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hQ.ne')]
      have h := prefix_value φ (convergePlace φ lt gf) (convergePlace φ lt gt) c.zero c.regular
        (c.equation j)
      rw [← val] at h
      exact h
  · exact ⟨∅, fun E _ _ F _ _ φ lt => absurd ⟨F, inferInstance, φ, lt⟩ nt⟩

end Data

/-! ### The first count, as the remaining input -/

/-- **The first count of Lemma `shortmultiple`** for values `τ` with a common denominator and
houses `≤ e^{δH}`. The constant `C` depends only on the point, `K₃` on the degree and the place. -/
def CountShape {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) (α : K) : Prop :=
  ∀ (E : IntermediateField ℚ K) [NumberField E] (αE : E) (aα : ℕ), (αE : K) = α → 0 < aα →
    IsIntegral ℤ ((aα : E) * αE) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      ∀ d u : ℕ, 0 < d → u ≤ d → ∀ ρ : ℝ, 0 < ρ → ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℕ in atTop, ∀ (τy : Fin a → E) (τf : Fin r → E) (Qt : ℕ), 0 < Qt →
          Real.log Qt ≤ δ * H →
          (∀ σ, IsIntegral ℤ ((Qt : E) * τy σ) ∧ house ((Qt : E) * τy σ) ≤ Real.exp (δ * H)) →
          (∀ σ, IsIntegral ℤ ((Qt : E) * τf σ) ∧ house ((Qt : E) * τf σ) ≤ Real.exp (δ * H)) →
            CountAt hs B φ α E αE d u C ρ ε K₃ H τy τf

/-- **`SeriesShape` from the first count.** -/
theorem seriesShape_of_count {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} (reg : ∀ j l, RegularOperator S (B j l)) {α : K}
    (count : CountShape hs B α) : SeriesShape hs B α := by
  intro E₀ _
  obtain ⟨s₁, tails⟩ := tail_data hs reg
  obtain ⟨s₂, vals⟩ := prefix_data hs reg α
  obtain ⟨E, nf, le, sub⟩ := field_exists E₀ (insert α (s₁ ∪ s₂))
  have hα : α ∈ E := sub (mem_coe.mpr (mem_insert_self _ _))
  have sub₁ : (s₁ : Set K) ⊆ E := fun x hx =>
    sub (mem_coe.mpr (mem_insert_of_mem (mem_union_left _ hx)))
  have sub₂ : (s₂ : Set K) ⊆ E := fun x hx =>
    sub (mem_coe.mpr (mem_insert_of_mem (mem_union_right _ hx)))
  obtain ⟨αE, eα⟩ : ∃ αE : E, (αE : K) = α := ⟨⟨α, hα⟩, rfl⟩
  obtain ⟨aα, haα, hint⟩ := integerScale αE
  obtain ⟨C, hC, cnt⟩ := count E αE aα eα haα hint
  obtain ⟨KT, e, hKT, td⟩ := tails E sub₁
  refine ⟨E, nf, αE, aα, C, le, eα, haα, hint, hC, ?_⟩
  intro F _ _ φ ln lt d u hd hu J ρ hJ hρ
  obtain ⟨K₃, hK₃, cnt'⟩ := cnt F φ ln lt d u hd hu ρ hρ
  refine ⟨KT, K₃, e, hKT, hK₃, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, cnt''⟩ := cnt' ε hε
  filter_upwards [td J hJ, vals E sub₂ F φ lt δ hδ, cnt'', eventually_ge_atTop 1]
    with H ⟨y, QT, hT, ym, QT1, QTl, hT1, hTl, yd, yp⟩ ⟨τ, Qt, hQt, Qtl, ht, tv⟩ hcnt H1
  have lH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast H1)
  have ev : ∀ j, valXi hs B φ α j - resE φ E (τ j) = evalA (resE φ E) αE (y j) := by
    intro j
    rw [tv j, evalA]
    refine tsum_congr fun n => ?_
    rw [← ym j, placeTerm, PowerSeries.coeff_map, ← eα]
    rfl
  exact ⟨fun σ => y (Sum.inl σ), fun ρ => y (Sum.inr ρ), fun σ => τ (Sum.inl σ),
    fun ρ => τ (Sum.inr ρ), QT, hT, 1,
    ⟨fun σ => ym _, fun ρ => ym _, QT1, QTl, hT1, hTl, le_rfl,
      Real.one_le_exp (mul_nonneg hKT lH), fun σ => yd _, fun ρ => yd _, fun σ => yp F φ ln _,
      fun ρ => yp F φ ln _, fun σ => ev _, fun ρ => ev _⟩,
    hcnt _ _ Qt hQt Qtl (fun σ => ht _) (fun ρ => ht _)⟩

end
end CandidateI.Thin.Final
