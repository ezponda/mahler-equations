import CandidateI.Thin.FinalShape

/-!
# Theorem `thin` of Article I: the prefixes and the coefficients of the tails

Article I, `papers/I/thin.tex`, Section `thinplan` (Tails) and Lemma `thintransfer`.

* `symbol_growth`: the coefficients of a regular symbol have logarithmic cost over a fixed finite
  set of algebraic constants.
* `dilation_growth`: the same for every partial sum of the expansion into complete terms, with
  constants independent of the scale; it applies to `F_B` and to all its tails.
* `prefix_fraction`: the prefixes `F_B - tail` at the scale `H` are rational with a common
  denominator of degree `m ≤ C H/(log H)²`, regular at `0` and at `α`, and the values of the
  numerators and of the denominator at `α` have cost `m`.
* `prefixShape`: the degree `o(H)` of `PrefixShape`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

variable {S : Alphabet} {L : Labels}

/-! ### Logarithmic cost -/

theorem basisSeed_none : basisSeed none = PowerSeries.X := impulseSeed

theorem seedOK (i : Option Label) : AllowedRHS (basisSeed i) := seedSpaceAllowed (seedMem i)

/-- The coefficients of a regular symbol have logarithmic cost. -/
theorem symbol_growth (hs : PrimeSet S) {C : RowRing S} (reg : RegularOperator S C) :
    ∃ (s : Constants) (k : ℕ), ∀ t n : ℕ, 0 < n → n < 2 ^ t → Weight s (k * t) (symCoeff C n) := by
  obtain ⟨s, k, h⟩ := growthSolution (I4Descenso.PrintedRotation.regularRowSolution hs reg (seedOK none))
  refine ⟨s, k, fun t n hn lt => ?_⟩
  have e : PowerSeries.coeff n (operateRow hs C (basisSeed none)) = symCoeff C n := by
    rw [operate_coeff hs C _ hn, sum_eq_single n]
    · rw [Nat.div_self hn, basisSeed_none, PowerSeries.coeff_one_X, mul_one]
    · intro d hd ne
      have hdn := (Nat.mem_divisors.mp hd).1
      have : n / d ≠ 1 := fun e => ne ((Nat.eq_of_dvd_of_div_eq_one hdn e))
      rw [basisSeed_none, PowerSeries.coeff_X, ite_eq_right this, mul_zero]
    · intro h
      exact absurd (Nat.mem_divisors_self n hn.ne') h
  exact e ▸ h t n lt

/-- The partial sums of the expansion into complete terms have logarithmic cost, uniformly in the
set of dilations. -/
theorem dilation_growth (hs : PrimeSet S) {J : Type} [Fintype J] {B : J → L → RowRing S}
    (reg : ∀ j l, RegularOperator S (B j l)) :
    ∃ (s : Constants) (k : ℕ), ∀ (j : J) (P : ℕ → Prop) (t n : ℕ), n < 2 ^ t →
      Weight s (k * t) (∑ d ∈ n.divisors.filter P, PowerSeries.coeff n (symTerm (B j) d)) := by
  choose u k hu using fun x : J × L => symbol_growth hs (reg x.1 x.2)
  choose v l hv using fun x : L => growthRHS (seedOK x.val)
  let s : Constants := univ.biUnion u ∪ univ.biUnion v
  let k' := ∑ x, k x
  let l' := ∑ x, l x
  refine ⟨s, k' + l' + Fintype.card L + 1, fun j P t n lt => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.divisors_zero, filter_empty, sum_empty]
    exact .zero _
  have ht : 0 < t := Nat.pos_of_ne_zero fun e => by
    rw [e, pow_zero] at lt
    omega
  have term : ∀ d ∈ n.divisors.filter P,
      Weight s ((k' * t + l' * t) + Fintype.card L) (PowerSeries.coeff n (symTerm (B j) d)) := by
    intro d hd
    have hdn := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hd0 := Nat.pos_of_dvd_of_pos hdn hn
    rw [coeff_symTerm]
    refine Weight.sum _ _ (by simpa using (Nat.lt_two_pow_self (n := Fintype.card L)).le) ?_
    intro x _
    rw [ite_eq_left hdn]
    refine Weight.mul ?_ ?_
    · exact .raise (weightExtend ((subset_biUnion_of_mem u (mem_univ (j, x))).trans
        subset_union_left) (hu (j, x) t d hd0 ((Nat.le_of_dvd hn hdn).trans_lt lt)))
        (Nat.mul_le_mul_right _ (single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
          (mem_univ (j, x))))
    · exact .raise (weightExtend ((subset_biUnion_of_mem v (mem_univ x)).trans
        subset_union_right) (hv x t _ ((Nat.div_le_self n d).trans_lt lt)))
        (Nat.mul_le_mul_right _ (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ x)))
  have size : (n.divisors.filter P).card ≤ 2 ^ t :=
    (card_filter_le _ _).trans ((Nat.card_divisors_le_self n).trans lt.le)
  refine .raise (Weight.sum _ _ size term) ?_
  have : Fintype.card L ≤ Fintype.card L * t := Nat.le_mul_of_pos_right _ ht
  nlinarith

/-! ### The prefix as a finite sum -/

/-- The exponents `a` with `s(a) < A`. -/
def expBelow (hs : PrimeSet S) (A : ℕ) : Finset (S →₀ ℕ) :=
  (range A).preimage (index S) (indexInj hs).injOn

theorem mem_expBelow (hs : PrimeSet S) {A : ℕ} {a : S →₀ ℕ} :
    a ∈ expBelow hs A ↔ index S a < A := by
  rw [expBelow, mem_preimage, mem_range]

theorem symTerm_index (hs : PrimeSet S) (B : L → RowRing S) (a : S →₀ ℕ) :
    symTerm B (index S a) =
      ∑ l : L, MvPowerSeries.coeff a (B l) • V (index S a) (basisSeed l.val) := by
  unfold symTerm
  simp_rw [symCoeff_index hs]

/-- **The prefix**: the finite sum of the complete terms of dilation `s < Bs`. -/
theorem prefix_eq (hs : PrimeSet S) (B : L → RowRing S) (Bs : ℝ) :
    action hs B - tailB (symExp hs B) Bs =
      ∑ x ∈ expBelow hs ⌈Bs⌉₊ ×ˢ (univ : Finset L),
        MvPowerSeries.coeff x.1 (B x.2) • V (index S x.1) (basisSeed x.2.val) := by
  rw [sum_product]
  simp_rw [← symTerm_index hs]
  apply PowerSeries.ext
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : PowerSeries.coeff 0 (tailB (symExp hs B) Bs) = 0 := by
      rw [tailB, PowerSeries.coeff_mk, Nat.divisors_zero, filter_empty, sum_empty]
    rw [map_sub, h1, sub_zero, map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply, action_zero]
    refine (sum_eq_zero fun a _ => ?_).symm
    rw [coeff_symTerm]
    refine sum_eq_zero fun l _ => ?_
    rw [ite_eq_left (dvd_zero _), Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (seedOK l.val).1, mul_zero]
  · rw [coeff_prefix _ _ hn, map_sum]
    change ∑ s ∈ _, PowerSeries.coeff n (symTerm B s) = _
    rw [← sum_image (s := expBelow hs ⌈Bs⌉₊) (g := index S)
      (f := fun s => PowerSeries.coeff n (symTerm B s)) fun a _ b _ h => indexInj hs h]
    have key : ∀ s, PowerSeries.coeff n (symTerm B s) ≠ 0 → s ∈ symSupport B ∧ s ∣ n :=
      fun s h => (symExp hs B).term_supp s n h
    refine sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
    · intro s h1 h2
      by_contra h
      obtain ⟨⟨l, a, -, e⟩, -⟩ := key s h
      refine h2 (mem_image.mpr ⟨a, (mem_expBelow hs).mpr ?_, e.symm⟩)
      rw [← e, Nat.lt_ceil]
      exact not_le.mp (mem_filter.mp h1).2
    · intro s h1 h2
      by_contra h
      obtain ⟨a, ha, e⟩ := mem_image.mp h1
      refine h2 (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(key s h).2, hn.ne'⟩, ?_⟩)
      rw [← e]
      exact not_le.mpr (Nat.lt_ceil.mp ((mem_expBelow hs).mp ha))

/-! ### The common denominator -/

/-- The elementary estimates for the count of the dilations below `H/(log H)^{|S|+2}`. -/
theorem prefix_scale (n : ℕ) : ∀ᶠ H : ℝ in atTop, 1 ≤ Real.log H ∧
    1 ≤ H / Real.log H ^ (n + 2) ∧
    ⌈H / Real.log H ^ (n + 2)⌉₊ ≤ 4 ^ ⌈Real.log H⌉₊ := by
  have small := (Real.isLittleO_pow_log_id_atTop (n := n + 2)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [small, eventually_ge_atTop (Real.exp 1)] with H h1 h2
  have H0 : 0 < H := (Real.exp_pos 1).trans_le h2
  have l1 : 1 ≤ Real.log H := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h2
  have p1 : 1 ≤ Real.log H ^ (n + 2) := one_le_pow₀ l1
  simp only [id, Real.norm_eq_abs, abs_of_pos H0, one_mul,
    abs_of_nonneg (zero_le_one.trans p1)] at h1
  refine ⟨l1, (one_le_div (by linarith)).mpr h1, ?_⟩
  rw [Nat.ceil_le]
  have e3 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc H / Real.log H ^ (n + 2) ≤ H := div_le_self H0.le p1
    _ = Real.exp (Real.log H) := (Real.exp_log H0).symm
    _ ≤ Real.exp (⌈Real.log H⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
    _ = Real.exp 1 ^ ⌈Real.log H⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 4 ^ ⌈Real.log H⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e3 _
    _ = ((4 ^ ⌈Real.log H⌉₊ : ℕ) : ℝ) := by push_cast; rfl

/-- **The prefixes** at the scale `H` have a common denominator of degree `≤ C H/(log H)²`, with
the costs of the values at `α`. -/
theorem prefix_fraction (hs : PrimeSet S) {J : Type} [Fintype J] {B : J → L → RowRing S}
    (reg : ∀ j l, RegularOperator S (B j l)) {F : Type} [NormedField F] (φ : K →+* F) {α : K}
    (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℝ), 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop, ∃ m : ℕ,
      (m : ℝ) * Real.log H ^ 2 ≤ C * H ∧
      Nonempty (CommonFraction s α m
        (fun j => action hs (B j) - tailB (symExp hs (B j)) (Fam.Bscale S H))) := by
  choose u k hu using fun x : J × L => symbol_growth hs (reg x.1 x.2)
  choose v l hv using fun x : L => placeDilations φ lt (seedOK x.val)
  obtain ⟨s, hs'⟩ : ∃ s : Constants, s = univ.biUnion u ∪ univ.biUnion v := ⟨_, rfl⟩
  have su : univ.biUnion u ⊆ s := hs' ▸ subset_union_left
  have sv : univ.biUnion v ⊆ s := hs' ▸ subset_union_right
  obtain ⟨K₀, eK⟩ : ∃ K₀ : ℕ, K₀ = ∑ x, k x + ∑ x, l x := ⟨_, rfl⟩
  let C : ℝ := Fintype.card J * (4 ^ S.card * Fintype.card L * (2 * K₀ + 1))
  refine ⟨s, C, by positivity, ?_⟩
  filter_upwards [prefix_scale S.card] with H ⟨l1, b1, up⟩
  let Bs : ℝ := H / Real.log H ^ (S.card + 2)
  let A : ℕ := ⌈Bs⌉₊
  let T := expBelow hs A
  let n : ℕ := (T ×ˢ (univ : Finset L)).card * (K₀ * A + 1)
  refine ⟨∑ _j : J, n, ?_, combineFractions (fun _ => n) fun j => ?_⟩
  · have hT : T.card ≤ (2 * ⌈Real.log H⌉₊) ^ Fintype.card S :=
      alphabetCount hs up T fun a h => (mem_expBelow hs).mp h
    have hM : (⌈Real.log H⌉₊ : ℝ) ≤ 2 * Real.log H := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans l1)
      linarith
    have hT' : (T.card : ℝ) ≤ 4 ^ S.card * Real.log H ^ S.card := by
      have h1 : (T.card : ℝ) ≤ (2 * (⌈Real.log H⌉₊ : ℝ)) ^ S.card := by
        rw [Fintype.card_coe] at hT
        exact_mod_cast hT
      refine h1.trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hA : (A : ℝ) ≤ 2 * Bs := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans b1)
      simp only [A, Bs] at *
      linarith
    have Bs1 : 1 ≤ Bs := b1
    have hn : (n : ℝ) ≤ 4 ^ S.card * Real.log H ^ S.card * Fintype.card L *
        ((2 * K₀ + 1) * Bs) := by
      have e : (n : ℝ) = T.card * Fintype.card L * (K₀ * A + 1) := by
        simp only [n, card_product, card_univ]
        push_cast
        ring
      rw [e]
      have h2 : (K₀ : ℝ) * A + 1 ≤ (2 * K₀ + 1) * Bs := by
        have := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) K₀)
        nlinarith
      gcongr
    have p : 0 < Real.log H := by linarith
    have eB : Bs * Real.log H ^ (S.card + 2) = H := div_mul_cancel₀ H (pow_pos p _).ne'
    rw [sum_const, card_univ, smul_eq_mul]
    push_cast
    calc (Fintype.card J : ℝ) * n * Real.log H ^ 2
        ≤ Fintype.card J * (4 ^ S.card * Real.log H ^ S.card * Fintype.card L *
          ((2 * K₀ + 1) * Bs)) * Real.log H ^ 2 := by gcongr
      _ = C * (Bs * Real.log H ^ (S.card + 2)) := by
          simp only [C]
          ring
      _ = C * H := by rw [eB]
  · rw [prefix_eq]
    refine fractionFinset _ _ fun x hx => ?_
    have hxA : index S x.1 < A := (mem_expBelow hs).mp (mem_product.mp hx).1
    have p0 := indexPos hs x.1
    have w := hu (j, x.2) (index S x.1) (index S x.1) p0 Nat.lt_two_pow_self
    rw [symCoeff_index hs] at w
    have w' : Weight s (k (j, x.2) * index S x.1) (MvPowerSeries.coeff x.1 (B j x.2)) :=
      weightExtend ((subset_biUnion_of_mem u (mem_univ (j, x.2))).trans su) w
    have f' : FractionBound s α (l x.2 * index S x.1) (V (index S x.1) (basisSeed x.2.val)) :=
      fractionRaise (hv x.2 _ p0)
        ((subset_biUnion_of_mem v (mem_univ x.2)).trans sv) le_rfl
    have cost : k (j, x.2) * index S x.1 + l x.2 * index S x.1 ≤ K₀ * A := by
      rw [← Nat.add_mul, eK]
      exact Nat.mul_le_mul (Nat.add_le_add
        (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ (j, x.2)))
        (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ x.2))) hxA.le
    exact fractionRaise (fractionSmul w' f') (Subset.refl s) cost

/-- `C H/(log H)² ≤ δ H` for large `H`. -/
theorem small_degree (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ H : ℝ in atTop,
    ∀ m : ℝ, m * Real.log H ^ 2 ≤ C * H → m ≤ δ * H := by
  have lim : Tendsto (fun H : ℝ => Real.log H ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [lim.eventually_ge_atTop (C / δ), lim.eventually_gt_atTop 0,
    eventually_ge_atTop 0] with H h1 h2 h3 m hm
  rw [div_le_iff₀ hδ] at h1
  refine le_of_mul_le_mul_right ?_ h2
  calc m * Real.log H ^ 2 ≤ C * H := hm
    _ ≤ Real.log H ^ 2 * δ * H := mul_le_mul_of_nonneg_right h1 h3
    _ = δ * H * Real.log H ^ 2 := by ring

/-- **`PrefixShape` for every regular list.** -/
theorem prefixShape (hs : PrimeSet S) {a r : ℕ} {B : Fin a ⊕ Fin r → L → RowRing S}
    (reg : ∀ j l, RegularOperator S (B j l)) : PrefixShape hs B := by
  intro δ hδ
  obtain ⟨s, C, -, h⟩ := prefix_fraction hs reg embed (α := 0) (by simp)
  filter_upwards [h, small_degree C hδ] with H ⟨m, hm, ⟨c⟩⟩ sm
  exact ⟨c.D, c.N, m, c.zero, c.degree, c.numerators, c.equation, sm m hm⟩

end
end CandidateI.Thin.Final
