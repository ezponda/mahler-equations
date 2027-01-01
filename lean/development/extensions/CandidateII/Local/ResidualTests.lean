import CandidateII.Principal
import Core.Order175

/-!
# Finite tests for the additive equations (Article II, Section 2, `loc:add`)

The equations of (R2) and (R3) are those of `hypotheses_1_2`: `rf` is the inclusion of `C[X]` in `C(X)`, `sig q f` is
`f(X^q)`, and `red C p` is the reduction of `p`.

* `pd f`: the total polar degree of `f`, the pole at infinity included, `pd 0 = 0`.
* `polarDegree s g`: the degree of the coefficientwise maximum of the polar divisors of the inputs `g i`, `i ∈ s`.
* `bound_R3`: a solution in (R3) has `pd f ≤ ⌊(pd A + pd B + p) / (q(ℓ-1)-1)⌋`.
* `bound_affine`: if `σf = U f + V₀`, then `pd f ≤ ⌊(pd U + pd V₀) / (q-1)⌋`.
* `space_R3`, `space_affine`: with `q^J > N`, `Y = {s^{q^j} : s ∈ Σ, 1 ≤ j ≤ J}` and `R = X^N ∏_{y ∈ Y} (X-y)^N`, every
  solution is a combination of `X^j / R`, `0 ≤ j ≤ deg R + N`, with `j > N` only for (R3).
* `affine_finite`: an affine equation is soluble exactly when a linear system over `C` with these unknowns is.
* `R2b_finite`: **(R2)(b)**, `q σf - f = X A'/A + n`, as a linear system for each `n`.
* `second_side_range`, `R2a_iff`, `R2a_finite`: **(R2)(a)**. If `u₀` solves the first equation, the second right hand side
  ranges over `(B/A)(u₀ - (σu₀)^ℓ + η)`, `η ∈ C`, and the pair is a linear system in the coefficients of `v₀` and `η`.

Difference: `U` may be any rational function in `bound_affine`. The bounds hold for any `N` above the printed one.
No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local.Residual
open II106 Polynomial Finset
open scoped Classical

variable {C : Type} [Field C]

/-! ## The polar degree -/

/-- The total polar degree: the degree of the denominator, plus the order of the pole at infinity. -/
def pd (f : RatFunc C) : ℕ := max f.num.natDegree f.denom.natDegree

/-- `pd` is the number of the finite poles plus the order of the pole at infinity. -/
theorem pd_eq_sum (f : RatFunc C) : pd f = f.denom.natDegree + (f.num.natDegree - f.denom.natDegree) := by
  unfold pd
  omega

theorem rf_eq (p : C[X]) : rf p = algebraMap C[X] (RatFunc C) p := rfl

theorem rf_ne {p : C[X]} (h : p ≠ 0) : rf p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr h

theorem rf_inj {p r : C[X]} (h : rf p = rf r) : p = r := IsFractionRing.injective C[X] (RatFunc C) h

theorem num_denom (f : RatFunc C) : rf f.num / rf f.denom = f := f.num_div_denom

theorem pd_div_le (a b : C[X]) (hb : b ≠ 0) : pd (rf a / rf b) ≤ max a.natDegree b.natDegree := by
  refine max_le_max ?_ (natDegree_le_of_dvd (RatFunc.denom_div_dvd a b) hb)
  by_cases ha : a = 0
  · subst ha
    simp [rf]
  · exact natDegree_le_of_dvd (RatFunc.num_div_dvd a hb) ha

theorem pd_div (a b : C[X]) (hb : b ≠ 0) (h : IsCoprime a b) : pd (rf a / rf b) = max a.natDegree b.natDegree := by
  refine le_antisymm (pd_div_le a b hb) ?_
  set f := rf a / rf b with hf
  have e : a * f.denom = f.num * b := by
    refine rf_inj ?_
    have h1 : rf f.num / rf f.denom = rf a / rf b := num_denom f
    rw [div_eq_div_iff (rf_ne f.denom_ne_zero) (rf_ne hb)] at h1
    simp only [rf_eq, map_mul] at h1 ⊢
    exact h1.symm
  have h2 : b ∣ f.denom := h.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ e.symm)
  have h1 : a ∣ f.num := h.dvd_of_dvd_mul_right (Dvd.intro _ e)
  refine max_le_max ?_ (natDegree_le_of_dvd h2 f.denom_ne_zero)
  by_cases h0 : f.num = 0
  · have : a = 0 := by
      rw [h0, zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_right f.denom_ne_zero
    rw [this, natDegree_zero]
    exact Nat.zero_le _
  · exact natDegree_le_of_dvd h1 h0

theorem pd_add_le (f g : RatFunc C) : pd (f + g) ≤ pd f + pd g := by
  have e : f + g = rf (f.num * g.denom + f.denom * g.num) / rf (f.denom * g.denom) := by
    conv_lhs => rw [← num_denom f, ← num_denom g, div_add_div _ _ (rf_ne f.denom_ne_zero) (rf_ne g.denom_ne_zero)]
    simp only [rf_eq, map_mul, map_add]
  rw [e]
  refine (pd_div_le _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).trans ?_
  have h1 := natDegree_add_le (f.num * g.denom) (f.denom * g.num)
  have h2 := natDegree_mul_le (p := f.num) (q := g.denom)
  have h3 := natDegree_mul_le (p := f.denom) (q := g.num)
  have h4 := natDegree_mul_le (p := f.denom) (q := g.denom)
  unfold pd
  omega

theorem pd_mul_le (f g : RatFunc C) : pd (f * g) ≤ pd f + pd g := by
  have e : f * g = rf (f.num * g.num) / rf (f.denom * g.denom) := by
    conv_lhs => rw [← num_denom f, ← num_denom g, div_mul_div_comm]
    simp only [rf_eq, map_mul]
  rw [e]
  refine (pd_div_le _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).trans ?_
  have h2 := natDegree_mul_le (p := f.num) (q := g.num)
  have h4 := natDegree_mul_le (p := f.denom) (q := g.denom)
  unfold pd
  omega

theorem pd_neg_le (f : RatFunc C) : pd (-f) ≤ pd f := by
  have e : -f = rf (-f.num) / rf f.denom := by
    conv_lhs => rw [← num_denom f, ← neg_div]
    simp only [rf_eq, map_neg]
  rw [e]
  refine (pd_div_le _ _ f.denom_ne_zero).trans ?_
  rw [natDegree_neg]
  exact le_rfl

theorem pd_sub_le (f g : RatFunc C) : pd (f - g) ≤ pd f + pd g := by
  rw [sub_eq_add_neg]
  exact (pd_add_le _ _).trans (Nat.add_le_add_left (pd_neg_le g) _)

theorem pd_inv_le (f : RatFunc C) : pd f⁻¹ ≤ pd f := by
  by_cases h : f = 0
  · rw [h, inv_zero]
  · have e : f⁻¹ = rf f.denom / rf f.num := by
      conv_lhs => rw [← num_denom f, inv_div]
    rw [e]
    exact (pd_div_le _ _ (RatFunc.num_ne_zero h)).trans (max_comm _ _).le

theorem pd_pow (f : RatFunc C) (n : ℕ) : pd (f ^ n) = n * pd f := by
  have e : f ^ n = rf (f.num ^ n) / rf (f.denom ^ n) := by
    conv_lhs => rw [← num_denom f, div_pow]
    simp only [rf_eq, map_pow]
  rw [e, pd_div _ _ (pow_ne_zero _ f.denom_ne_zero) f.isCoprime_num_denom.pow, natDegree_pow, natDegree_pow, pd,
    Nat.mul_max_mul_left]

theorem comp_ne {q : ℕ} (hq : 0 < q) {d : C[X]} (h : d ≠ 0) : d.comp (X ^ q) ≠ 0 := by
  rw [← expand_eq_comp_X_pow]
  exact (expand_ne_zero hq).mpr h

theorem comp_coprime {q : ℕ} (hq : 0 < q) (f : RatFunc C) : IsCoprime (f.num.comp (X ^ q)) (f.denom.comp (X ^ q)) := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
  exact (isCoprime_expand hq.ne').mpr f.isCoprime_num_denom

theorem pd_sig {q : ℕ} (hq : 0 < q) (f : RatFunc C) : pd (sig q f) = q * pd f := by
  rw [sig, pd_div _ _ (comp_ne hq f.denom_ne_zero) (comp_coprime hq f), pd, ← expand_eq_comp_X_pow,
    ← expand_eq_comp_X_pow, natDegree_expand, natDegree_expand, mul_comm _ q, mul_comm _ q, Nat.mul_max_mul_left]

theorem pd_const (c : C) : pd (rf (Polynomial.C c)) = 0 := by
  have h := pd_div_le (Polynomial.C c) 1 one_ne_zero
  rw [natDegree_C, natDegree_one, max_self] at h
  have e : rf (1 : C[X]) = 1 := map_one _
  rw [e, div_one] at h
  exact Nat.le_zero.mp h

/-! ## The bounds -/

/-- **The bound for an affine equation** `σf = U f + V₀`. -/
theorem bound_affine {q : ℕ} (hq : 2 ≤ q) {f U V₀ : RatFunc C} (h : sig q f = U * f + V₀) :
    pd f ≤ (pd U + pd V₀) / (q - 1) := by
  have h1 : q * pd f ≤ pd U + pd f + pd V₀ := by
    rw [← pd_sig (by omega) f, h]
    exact (pd_add_le _ _).trans (Nat.add_le_add_right (pd_mul_le _ _) _)
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub, mul_one, mul_comm]
  omega

/-- The long equation: `qℓ pd f ≤ pd B + pd f + pd A + q pd f + pd G`, and the resulting bound. -/
theorem bound_long {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 2 ≤ ℓ) (hqℓ : Nat.Coprime q ℓ) {A B f G : RatFunc C} (hB : B ≠ 0)
    (h : f - A * sig q f - B * sig q f ^ ℓ = G) {p : ℕ} (hp : pd G ≤ p) :
    pd f ≤ (pd A + pd B + p) / (q * (ℓ - 1) - 1) := by
  have pos : 2 ≤ q * (ℓ - 1) := by
    by_cases h2 : ℓ = 2
    · subst h2
      omega
    · exact hq.trans (Nat.le_mul_of_pos_right q (by omega))
  have e : sig q f ^ ℓ = B⁻¹ * (f - A * sig q f - G) := by
    rw [← h]
    field_simp
    ring
  have h1 : q * ℓ * pd f ≤ pd B + (pd f + (pd A + q * pd f) + p) := by
    have s := pd_sig (by omega : 0 < q) f
    calc q * ℓ * pd f = pd (sig q f ^ ℓ) := by rw [pd_pow, s]; ring
      _ ≤ pd B⁻¹ + pd (f - A * sig q f - G) := by rw [e]; exact pd_mul_le _ _
      _ ≤ pd B + (pd f + (pd A + q * pd f) + p) := by
        refine Nat.add_le_add (pd_inv_le B) ((pd_sub_le _ _).trans (Nat.add_le_add ((pd_sub_le _ _).trans ?_) hp))
        rw [← s]
        exact Nat.add_le_add_left (pd_mul_le _ _) _
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub, mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : q * (k + 1) * pd f = pd f * (q * k) + q * pd f := by ring
  omega

/-! ## The polar divisor of the inputs -/

section Inputs
variable {ι : Type} (s : Finset ι) (g : ι → RatFunc C)

/-- The finite part of the coefficientwise maximum of the polar divisors. -/
def polarMax (y : C) : ℕ := s.sup fun i => (g i).denom.rootMultiplicity y

/-- The finite poles of the inputs. -/
def polarSet : Finset C := s.biUnion fun i => (g i).denom.roots.toFinset

/-- **`p`**: the degree of the coefficientwise maximum of the polar divisors of the inputs on the projective line. -/
def polarDegree : ℕ := ∑ y ∈ polarSet s g, polarMax s g y +
  s.sup fun i => (g i).num.natDegree - (g i).denom.natDegree

theorem dvd_prod [IsAlgClosed C] {d : C[X]} (hd : d ≠ 0) (T : Finset C) (m : C → ℕ)
    (h : ∀ y, d.eval y = 0 → y ∈ T ∧ d.rootMultiplicity y ≤ m y) : d ∣ ∏ y ∈ T, (X - Polynomial.C y) ^ m y := by
  have h0 : ∏ y ∈ T, (X - Polynomial.C y) ^ m y ≠ 0 := prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y)
  rw [IsAlgClosed.dvd_iff_roots_le_roots hd h0, Multiset.le_iff_count]
  intro y
  rw [count_roots, count_roots]
  by_cases hy : d.eval y = 0
  · exact (h y hy).2.trans ((le_rootMultiplicity_iff h0).mpr (dvd_prod_of_mem _ (h y hy).1))
  · rw [rootMultiplicity_eq_zero hy]
    exact Nat.zero_le _

/-- The polar degree of a combination of the inputs is at most `p`. -/
theorem pd_sum_le [IsAlgClosed C] (lam : ι → C) : pd (∑ i ∈ s, rf (Polynomial.C (lam i)) * g i) ≤ polarDegree s g := by
  set L : C[X] := ∏ y ∈ polarSet s g, (X - Polynomial.C y) ^ polarMax s g y with hL
  have L0 : L ≠ 0 := prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y)
  have degL : L.natDegree = ∑ y ∈ polarSet s g, polarMax s g y := by
    rw [hL, natDegree_prod _ _ fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y)]
    exact sum_congr rfl fun y _ => by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have dvd (i) (hi : i ∈ s) : (g i).denom ∣ L := dvd_prod (g i).denom_ne_zero _ _ fun y hy =>
    ⟨mem_biUnion.mpr ⟨i, hi, Multiset.mem_toFinset.mpr ((mem_roots (g i).denom_ne_zero).mpr hy)⟩,
      le_sup (f := fun i => (g i).denom.rootMultiplicity y) hi⟩
  choose! e he using dvd
  have sum : ∑ i ∈ s, rf (Polynomial.C (lam i)) * g i =
      rf (∑ i ∈ s, Polynomial.C (lam i) * ((g i).num * e i)) / rf L := by
    have h1 : rf (∑ i ∈ s, Polynomial.C (lam i) * ((g i).num * e i)) =
        ∑ i ∈ s, rf (Polynomial.C (lam i)) * (rf (g i).num * rf (e i)) := by
      simp only [rf_eq, map_sum, map_mul]
    rw [h1, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have e0 : e i ≠ 0 := fun h => L0 (by rw [he i hi, h, mul_zero])
    have h2 : rf L = rf (g i).denom * rf (e i) := by
      conv_lhs => rw [he i hi]
      simp only [rf_eq, map_mul]
    rw [h2, mul_div_assoc, mul_div_mul_right _ _ (rf_ne e0), num_denom]
  rw [sum]
  refine (pd_div_le _ _ L0).trans (max_le ?_ (by rw [degL]; exact Nat.le_add_right _ _))
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have e0 : e i ≠ 0 := fun h => L0 (by rw [he i hi, h, mul_zero])
  have h1 : L.natDegree = (g i).denom.natDegree + (e i).natDegree := by
    conv_lhs => rw [he i hi]
    exact natDegree_mul (g i).denom_ne_zero e0
  have h2 : (g i).num.natDegree - (g i).denom.natDegree ≤ s.sup fun i => (g i).num.natDegree - (g i).denom.natDegree :=
    le_sup (f := fun i => (g i).num.natDegree - (g i).denom.natDegree) hi
  have h3 := natDegree_C_mul_le (lam i) ((g i).num * e i)
  have h4 := natDegree_mul_le (p := (g i).num) (q := e i)
  rw [polarDegree, ← degL]
  omega

end Inputs

/-! ## The poles of a solution -/

/-- `Y = {s^{q^j} : s ∈ Σ, 1 ≤ j ≤ J}`. -/
def orbitSet (S : Finset C) (q J : ℕ) : Finset C := (S ×ˢ Icc 1 J).image fun z => z.1 ^ q ^ z.2

/-- `R = X^N ∏_{y ∈ Y} (X-y)^N`. -/
def denominator (Y : Finset C) (N : ℕ) : C[X] := X ^ N * ∏ y ∈ Y, (X - Polynomial.C y) ^ N

theorem denominator_ne (Y : Finset C) (N : ℕ) : denominator Y N ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y))

/-- A nonzero finite pole outside `Y` would propagate to `q^J` distinct preimages. -/
theorem poles_mem [IsAlgClosed C] {q J N : ℕ} (qn : (q : C) ≠ 0) {f : RatFunc C} (hN : pd f ≤ N) (hJ : N < q ^ J)
    (S : Finset C) (step : ∀ s, s ≠ 0 → f.denom.eval (s ^ q) = 0 → f.denom.eval s = 0 ∨ s ∈ S) (y : C) (hy : y ≠ 0)
    (hf : f.denom.eval y = 0) : y ∈ orbitSet S q J := by
  by_contra out
  have q0 : q ≠ 0 := fun h => qn (by rw [h, Nat.cast_zero])
  have H : ∀ j ≤ J, ∀ s, s ^ q ^ j = y → f.denom.eval s = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ s hs
      rw [pow_zero, pow_one] at hs
      rwa [hs]
    | succ j ih =>
      intro hj s hs
      have s0 : s ≠ 0 := by
        rintro rfl
        exact hy (by rw [← hs, zero_pow (pow_ne_zero _ q0)])
      refine (step s s0 (ih (by omega) (s ^ q) (by rw [← pow_mul, ← pow_succ']; exact hs))).resolve_right fun hS => ?_
      exact out (mem_image.mpr ⟨(s, j + 1), mem_product.mpr ⟨hS, mem_Icc.mpr ⟨by omega, hj⟩⟩, hs⟩)
  let P : C[X] := X ^ q ^ J - Polynomial.C y
  have sep : P.Separable := separable_X_pow_sub_C y (by rw [Nat.cast_pow]; exact pow_ne_zero _ qn) hy
  have card : P.roots.toFinset.card = q ^ J := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), IsAlgClosed.card_roots_eq_natDegree]
    exact natDegree_X_pow_sub_C
  have sub : P.roots.toFinset ⊆ f.denom.roots.toFinset := by
    intro s hs
    rw [Multiset.mem_toFinset, mem_roots'] at hs ⊢
    refine ⟨f.denom_ne_zero, H J le_rfl s ?_⟩
    have := hs.2
    simp only [P, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  have h1 := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f.denom))
  have h2 : f.denom.natDegree ≤ pd f := le_max_right _ _
  omega

/-- The finite space: if all the nonzero finite poles lie in `Y` and `pd f ≤ N`, then `f` is a combination of `X^j / R`,
`0 ≤ j ≤ deg R + N`; if moreover `f` vanishes at zero, only `j > N` occurs. -/
theorem mem_space [IsAlgClosed C] {N : ℕ} {f : RatFunc C} (hN : pd f ≤ N) (Y : Finset C)
    (poles : ∀ y, y ≠ 0 → f.denom.eval y = 0 → y ∈ Y) :
    ∃ c : ℕ → C, f = ∑ j ∈ range ((denominator Y N).natDegree + N + 1),
        rf (Polynomial.C (c j)) * (rf (X ^ j) / rf (denominator Y N)) ∧
      (f.denom.eval 0 ≠ 0 → f.num.eval 0 = 0 → ∀ j ≤ N, c j = 0) := by
  have mult (y : C) : f.denom.rootMultiplicity y ≤ N :=
    ((count_roots (p := f.denom) (a := y)).symm.le.trans (Multiset.count_le_card _ _)).trans
      ((card_roots' _).trans ((le_max_right _ _).trans hN))
  have h0 := denominator_ne Y N
  have dvd : f.denom ∣ denominator Y N := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots f.denom_ne_zero h0, Multiset.le_iff_count]
    intro y
    rw [count_roots, count_roots]
    by_cases hy : f.denom.eval y = 0
    · refine (mult y).trans ((le_rootMultiplicity_iff h0).mpr ?_)
      by_cases y0 : y = 0
      · rw [y0, map_zero, sub_zero]
        exact Dvd.intro _ rfl
      · exact (dvd_prod_of_mem (fun y => (X - Polynomial.C y) ^ N) (poles y y0 hy)).trans (Dvd.intro_left _ rfl)
    · rw [rootMultiplicity_eq_zero hy]
      exact Nat.zero_le _
  obtain ⟨E, hE⟩ := dvd
  have E0 : E ≠ 0 := fun h => h0 (by rw [hE, h, mul_zero])
  have hf : f = rf (f.num * E) / rf (denominator Y N) := by
    have h1 : rf (f.num * E) = rf f.num * rf E := map_mul _ _ _
    have h2 : rf (denominator Y N) = rf f.denom * rf E := by
      rw [hE]
      exact map_mul _ _ _
    rw [h1, h2, mul_div_mul_right _ _ (rf_ne E0), num_denom]
  have deg : (f.num * E).natDegree < (denominator Y N).natDegree + N + 1 := by
    have h1 := natDegree_mul_le (p := f.num) (q := E)
    have h2 : (denominator Y N).natDegree = f.denom.natDegree + E.natDegree := by
      rw [hE, natDegree_mul f.denom_ne_zero E0]
    have h3 : f.num.natDegree ≤ N := (le_max_left _ _).trans hN
    omega
  refine ⟨(f.num * E).coeff, ?_, fun d0 n0 j hj => ?_⟩
  · conv_lhs => rw [hf, as_sum_range_C_mul_X_pow' (f.num * E) deg]
    have h1 : rf (∑ i ∈ range ((denominator Y N).natDegree + N + 1), Polynomial.C ((f.num * E).coeff i) * X ^ i) =
        ∑ i ∈ range ((denominator Y N).natDegree + N + 1), rf (Polynomial.C ((f.num * E).coeff i)) * rf (X ^ i) := by
      simp only [rf_eq, map_sum, map_mul]
    rw [h1, sum_div]
    exact sum_congr rfl fun i _ => mul_div_assoc _ _ _
  · have cop : IsCoprime (X ^ N) f.denom := by
      refine IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).mpr fun h => d0 ?_)
      rw [X_dvd_iff, coeff_zero_eq_eval_zero] at h
      exact h
    have hXE : X ^ N ∣ E := cop.dvd_of_dvd_mul_left (hE ▸ Dvd.intro _ rfl)
    have hX : X ∣ f.num := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact n0
    have : X ^ (N + 1) ∣ f.num * E := by
      rw [pow_succ']
      exact mul_dvd_mul hX hXE
    exact X_pow_dvd_iff.mp this j (by omega)

/-! ## The equation (R3) -/

theorem eval_sig {q : ℕ} (p : C[X]) (s : C) : (p.comp (X ^ q)).eval s = p.eval (s ^ q) := by
  rw [eval_comp, eval_pow, eval_X]

theorem coprime_eval {a b : C[X]} (h : IsCoprime a b) {s : C} (hb : b.eval s = 0) : a.eval s ≠ 0 := by
  obtain ⟨u, v, e⟩ := h
  intro ha
  have := congrArg (eval s) e
  rw [eval_add, eval_mul, eval_mul, ha, hb, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

/-- In (R3) the long term dominates an arriving pole. -/
theorem step_long {q ℓ : ℕ} (hq : 0 < q) (hℓ : 2 ≤ ℓ) {A B : C[X]} {f G : RatFunc C}
    (h : f - rf A * sig q f - rf B * sig q f ^ ℓ = G) (s : C) (hs : f.denom.eval (s ^ q) = 0) :
    f.denom.eval s = 0 ∨ B.eval s = 0 ∨ G.denom.eval s = 0 := by
  set n := f.num.comp (X ^ q) with hn
  set d := f.denom.comp (X ^ q) with hd
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have d0 : rf d ≠ 0 := rf_ne (comp_ne hq f.denom_ne_zero)
  have f0 : rf f.denom ≠ 0 := rf_ne f.denom_ne_zero
  have g0 : rf G.denom ≠ 0 := rf_ne G.denom_ne_zero
  have e : B * n ^ (k + 2) * f.denom * G.denom =
      d * (d ^ k * (f.num * d * G.denom - A * n * f.denom * G.denom - G.num * f.denom * d)) := by
    refine rf_inj ?_
    have h1 : rf f.num / rf f.denom - rf A * (rf n / rf d) - rf B * (rf n / rf d) ^ (k + 2) =
        rf G.num / rf G.denom := by
      rw [num_denom, num_denom]
      exact h
    simp only [rf_eq, map_mul, map_sub, map_pow] at h1 d0 f0 g0 ⊢
    rw [div_pow] at h1
    field_simp at h1
    refine mul_left_cancel₀ d0 ?_
    linear_combination (-1 : RatFunc C) * h1
  have hds : d.eval s = 0 := by rw [hd, eval_sig, hs]
  have ns : n.eval s ≠ 0 := coprime_eval (comp_coprime hq f) hds
  have E := congrArg (eval s) e
  rw [eval_mul (p := d), hds, zero_mul, eval_mul, eval_mul, eval_mul, eval_pow] at E
  rcases mul_eq_zero.mp E with E | E
  · rcases mul_eq_zero.mp E with E | E
    · exact Or.inr (Or.inl ((mul_eq_zero.mp E).resolve_right (pow_ne_zero _ ns)))
    · exact Or.inl E
  · exact Or.inr (Or.inr E)

/-- The same step for an affine equation with `U` polynomial. -/
theorem step_affine {q : ℕ} (hq : 0 < q) {U : C[X]} {f V₀ : RatFunc C} (h : sig q f = rf U * f + V₀) (s : C)
    (hs : f.denom.eval (s ^ q) = 0) : f.denom.eval s = 0 ∨ V₀.denom.eval s = 0 := by
  set n := f.num.comp (X ^ q) with hn
  set d := f.denom.comp (X ^ q) with hd
  have d0 : rf d ≠ 0 := rf_ne (comp_ne hq f.denom_ne_zero)
  have f0 : rf f.denom ≠ 0 := rf_ne f.denom_ne_zero
  have g0 : rf V₀.denom ≠ 0 := rf_ne V₀.denom_ne_zero
  have e : n * f.denom * V₀.denom = d * (U * f.num * V₀.denom + V₀.num * f.denom) := by
    refine rf_inj ?_
    have h1 : rf n / rf d = rf U * (rf f.num / rf f.denom) + rf V₀.num / rf V₀.denom := by
      rw [num_denom, num_denom]
      exact h
    simp only [rf_eq, map_mul, map_add] at h1 d0 f0 g0 ⊢
    field_simp at h1
    linear_combination h1
  have hds : d.eval s = 0 := by rw [hd, eval_sig, hs]
  have ns : n.eval s ≠ 0 := coprime_eval (comp_coprime hq f) hds
  have E := congrArg (eval s) e
  rw [eval_mul (p := d), hds, zero_mul, eval_mul, eval_mul] at E
  rcases mul_eq_zero.mp E with E | E
  · exact Or.inl ((mul_eq_zero.mp E).resolve_left ns)
  · exact Or.inr E

/-- **The finite space for an affine equation** `σf = U f + V₀` with `U` polynomial. `S` contains the nonzero finite
poles of `V₀`, and `N` is at least the printed bound. -/
theorem space_affine [IsAlgClosed C] {q : ℕ} (hq : 2 ≤ q) (qn : (q : C) ≠ 0) {U : C[X]} {f V₀ : RatFunc C}
    (h : sig q f = rf U * f + V₀) {N J : ℕ} (hN : (pd (rf U) + pd V₀) / (q - 1) ≤ N) (hJ : N < q ^ J) (S : Finset C)
    (hS : ∀ s, s ≠ 0 → V₀.denom.eval s = 0 → s ∈ S) :
    ∃ c : ℕ → C, f = ∑ j ∈ range ((denominator (orbitSet S q J) N).natDegree + N + 1),
      rf (Polynomial.C (c j)) * (rf (X ^ j) / rf (denominator (orbitSet S q J) N)) := by
  have b := (bound_affine hq h).trans hN
  obtain ⟨c, hc, _⟩ := mem_space b (orbitSet S q J) (poles_mem qn b hJ S fun s s0 hs =>
    (step_affine (by omega) h s hs).imp_right (hS s s0))
  exact ⟨c, hc⟩

section Data
variable {ℓ q : ℕ} [hp : Fact ℓ.Prime] {I : Type} {G : I → Type} (t : Data ℓ q I G) (c : I)

/-- The reduced input `ḡ = p̄_g / (1 - X^a)^b` of (R3). -/
def input (C : Type) [Field C] (g : G c) : RatFunc C := rf (red C (t.p c g)) / rf ((1 - X ^ t.a c g) ^ t.b c g)

/-- `f` solves the equation of (R3) for the chosen inputs `s` and the coefficients `lam`. -/
def SolvesR3 (s : Finset (G c)) (lam : G c → C) (f : RatFunc C) : Prop :=
  f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
    f - rf (red C (t.A c)) * sig q f - rf (red C (t.B c)) * sig q f ^ ℓ =
      ∑ g ∈ s, rf (Polynomial.C (lam g) * red C (t.p c g)) / rf ((1 - X ^ t.a c g) ^ t.b c g)

/-- The third residual test of `hypotheses_1_2`, for the index `c`, in terms of `SolvesR3`. -/
def TestR3 (C : Type) [Field C] : Prop := ∀ s : Finset (G c), ∀ lam : G c → C, (∃ g ∈ s, lam g ≠ 0) →
  ¬ ∃ f : RatFunc C, SolvesR3 t c s lam f

omit hp in
/-- (R3) of `hypotheses_1_2` is `TestR3` for every index. -/
theorem testR3_of_tests (h : tests C t) : TestR3 t c C := (h.2.2.2 c).2.2

omit hp in
theorem input_sum (s : Finset (G c)) (lam : G c → C) :
    ∑ g ∈ s, rf (Polynomial.C (lam g) * red C (t.p c g)) / rf ((1 - X ^ t.a c g) ^ t.b c g) =
      ∑ g ∈ s, rf (Polynomial.C (lam g)) * input t c C g :=
  sum_congr rfl fun g _ => by
    rw [input, ← mul_div_assoc]
    exact congrArg (· / _) (map_mul _ _ _)

/-- `N_pol` for (R3). -/
def boundR3 (C : Type) [Field C] (s : Finset (G c)) : ℕ :=
  (pd (rf (red C (t.A c))) + pd (rf (red C (t.B c))) + polarDegree s (input t c C)) / (q * (ℓ - 1) - 1)

/-- **The polar bound in (R3)**: `pd f ≤ N_pol = ⌊(pd A + pd B + p) / (q(ℓ-1)-1)⌋`. -/
theorem bound_R3 [IsAlgClosed C] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (hB : red C (t.B c) ≠ 0) {s : Finset (G c)}
    {lam : G c → C} {f : RatFunc C} (h : SolvesR3 t c s lam f) : pd f ≤ boundR3 t c C s :=
  bound_long hq hp.out.two_le hqℓ (rf_ne hB) (h.2.2.trans (input_sum t c s lam)) (pd_sum_le s (input t c C) lam)

/-- `Σ` for (R3): the nonzero finite poles of the inputs and the nonzero zeros of `B`. -/
def sigmaR3 (C : Type) [Field C] (s : Finset (G c)) : Finset C :=
  (polarSet s (input t c C) ∪ (red C (t.B c)).roots.toFinset).erase 0

/-- A pole of a combination of the inputs is a pole of an input. -/
theorem pole_sum {ι : Type} (s : Finset ι) (g : ι → RatFunc C) (lam : ι → C) {y : C}
    (h : (∑ i ∈ s, rf (Polynomial.C (lam i)) * g i).denom.eval y = 0) : y ∈ polarSet s g := by
  by_contra out
  have H (i) (hi : i ∈ s) : (g i).denom.eval y ≠ 0 := fun e =>
    out (mem_biUnion.mpr ⟨i, hi, Multiset.mem_toFinset.mpr ((mem_roots (g i).denom_ne_zero).mpr e)⟩)
  have K : ∀ s' ⊆ s, (∑ i ∈ s', rf (Polynomial.C (lam i)) * g i).denom.eval y ≠ 0 := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp
    | insert i s' hi ih =>
      intro hs
      rw [sum_insert hi]
      have h1 := RatFunc.denom_add_dvd (rf (Polynomial.C (lam i)) * g i) (∑ i ∈ s', rf (Polynomial.C (lam i)) * g i)
      have h2 := RatFunc.denom_mul_dvd (rf (Polynomial.C (lam i))) (g i)
      have h3 : (rf (Polynomial.C (lam i))).denom = 1 := RatFunc.denom_algebraMap _
      rw [h3, one_mul] at h2
      intro e
      have h4 := eval_eq_zero_of_dvd_of_eval_eq_zero h1 e
      rw [eval_mul] at h4
      rcases mul_eq_zero.mp h4 with h4 | h4
      · exact H i (hs (mem_insert_self i s')) (eval_eq_zero_of_dvd_of_eval_eq_zero h2 h4)
      · exact ih ((subset_insert i s').trans hs) h4
  exact K s Subset.rfl h

/-- **The finite space for (R3)**: with `q^J > N_pol`, every solution is a combination of `X^j / R`,
`N_pol < j ≤ deg R + N_pol`. -/
theorem space_R3 [IsAlgClosed C] [CharP C ℓ] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (hB : red C (t.B c) ≠ 0)
    {s : Finset (G c)} {lam : G c → C} {f : RatFunc C} (h : SolvesR3 t c s lam f) {J : ℕ} (hJ : boundR3 t c C s < q ^ J) :
    let N := boundR3 t c C s
    let R := denominator (orbitSet (sigmaR3 t c C s) q J) N
    ∃ a : ℕ → C, f = ∑ j ∈ Ioc N (R.natDegree + N), rf (Polynomial.C (a j)) * (rf (X ^ j) / rf R) := by
  intro N R
  have b := bound_R3 t c hq hqℓ hB h
  have qn : (q : C) ≠ 0 := fun e => by
    have h1 : ℓ ∣ Nat.gcd q ℓ := Nat.dvd_gcd ((CharP.cast_eq_zero_iff C ℓ q).mp e) dvd_rfl
    rw [hqℓ] at h1
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨a, ha, h0⟩ := mem_space b (orbitSet (sigmaR3 t c C s) q J) (poles_mem qn b hJ _ fun y y0 hy => by
    refine (step_long (by omega) hp.out.two_le (h.2.2.trans (input_sum t c s lam)) y hy).imp_right fun e => ?_
    refine mem_erase.mpr ⟨y0, mem_union.mpr ?_⟩
    rcases e with e | e
    · exact Or.inr (Multiset.mem_toFinset.mpr ((mem_roots hB).mpr e))
    · exact Or.inl (pole_sum s _ lam e))
  refine ⟨a, ha.trans (sum_subset (fun j hj => ?_) fun j hj hn => ?_).symm⟩
  · rw [mem_Ioc] at hj
    exact mem_range.mpr (show j < R.natDegree + N + 1 by omega)
  · have hj : j < R.natDegree + N + 1 := mem_range.mp hj
    have : j ≤ N := by
      by_contra hc
      exact hn (mem_Ioc.mpr ⟨Nat.lt_of_not_le hc, Nat.lt_succ_iff.mp hj⟩)
    have z : rf (Polynomial.C (0 : C)) = 0 := by rw [map_zero]; exact map_zero _
    rw [h0 h.1 h.2.1 j this, z, zero_mul]

end Data

/-! ## The equations (R2) -/

section Affine
variable {q : ℕ}

theorem sig_add (hq : 0 < q) (f g : RatFunc C) : sig q (f + g) = sig q f + sig q g := by
  simp only [II175.sigEq hq, map_add]

theorem sig_sub (hq : 0 < q) (f g : RatFunc C) : sig q (f - g) = sig q f - sig q g := by
  simp only [II175.sigEq hq, map_sub]

theorem sig_mul (hq : 0 < q) (f g : RatFunc C) : sig q (f * g) = sig q f * sig q g := by
  simp only [II175.sigEq hq, map_mul]

theorem sig_sum (hq : 0 < q) {ι : Type} (s : Finset ι) (f : ι → RatFunc C) :
    sig q (∑ i ∈ s, f i) = ∑ i ∈ s, sig q (f i) := by
  simp only [II175.sigEq hq, map_sum]

theorem sig_const (hq : 0 < q) (c : C) : sig q (rf (Polynomial.C c)) = rf (Polynomial.C c) := by
  rw [II175.sigEq hq]
  refine (II174.sub_emb hq (Polynomial.C c)).trans ?_
  rw [expand_C]
  rfl

/-- The functions fixed by `σ` are the constants. -/
theorem sig_fixed (hq : 2 ≤ q) {f : RatFunc C} (h : sig q f = f) : ∃ c : C, f = rf (Polynomial.C c) := by
  have e := pd_sig (by omega : 0 < q) f
  rw [h] at e
  have z : pd f = 0 := by
    by_contra hz
    have : 2 * pd f ≤ q * pd f := Nat.mul_le_mul_right _ hq
    omega
  have n0 : f.num.natDegree = 0 := Nat.le_zero.mp ((le_max_left _ _).trans z.le)
  have d0 : f.denom.natDegree = 0 := Nat.le_zero.mp ((le_max_right _ _).trans z.le)
  have d1 : f.denom = 1 := eq_one_of_monic_natDegree_zero f.monic_denom d0
  refine ⟨f.num.coeff 0, ?_⟩
  conv_lhs => rw [← num_denom f, d1, eq_C_of_natDegree_eq_zero n0]
  have : rf (1 : C[X]) = 1 := map_one _
  rw [this, div_one]

/-- **The affine tests are linear systems**: `σf = U f + V₀` is soluble exactly when the linear system
`∑_j c_j (h_j(X^q) - U h_j) = V₀`, `h_j = X^j / R`, `0 ≤ j ≤ deg R + N`, has a solution `(c_j)` over `C`. -/
theorem affine_finite [IsAlgClosed C] (hq : 2 ≤ q) (qn : (q : C) ≠ 0) (U : C[X]) (V₀ : RatFunc C) {N J : ℕ}
    (hN : (pd (rf U) + pd V₀) / (q - 1) ≤ N) (hJ : N < q ^ J) (S : Finset C)
    (hS : ∀ s, s ≠ 0 → V₀.denom.eval s = 0 → s ∈ S) :
    let R := denominator (orbitSet S q J) N
    (∃ f, sig q f = rf U * f + V₀) ↔
      ∃ c : ℕ → C, ∑ j ∈ range (R.natDegree + N + 1),
        rf (Polynomial.C (c j)) * (sig q (rf (X ^ j) / rf R) - rf U * (rf (X ^ j) / rf R)) = V₀ := by
  intro R
  have E (c : ℕ → C) : sig q (∑ j ∈ range (R.natDegree + N + 1), rf (Polynomial.C (c j)) * (rf (X ^ j) / rf R)) -
      rf U * ∑ j ∈ range (R.natDegree + N + 1), rf (Polynomial.C (c j)) * (rf (X ^ j) / rf R) =
      ∑ j ∈ range (R.natDegree + N + 1),
        rf (Polynomial.C (c j)) * (sig q (rf (X ^ j) / rf R) - rf U * (rf (X ^ j) / rf R)) := by
    rw [sig_sum (by omega), mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sig_mul (by omega), sig_const (by omega)]
    ring
  constructor
  · rintro ⟨f, h⟩
    obtain ⟨c, hc⟩ := space_affine hq qn h hN hJ S hS
    refine ⟨c, ?_⟩
    rw [← E c, ← hc, h]
    ring
  · rintro ⟨c, h⟩
    refine ⟨∑ j ∈ range (R.natDegree + N + 1), rf (Polynomial.C (c j)) * (rf (X ^ j) / rf R), ?_⟩
    rw [← h, ← E c]
    ring

/-- **(R2)(b) as linear systems.** Let `T = X A'/A` and let `n` be an integer. The equation `q σf - f = T + n` is
`σf = q⁻¹ f + q⁻¹ (T + n)`, an affine equation with constant `U`. One bound `N` and one set `S` serve for all `n`: it is
soluble exactly when `∑_j c_j (q h_j(X^q) - h_j) = T + n` has a solution `(c_j)` over `C`, `h_j = X^j / R`. -/
theorem R2b_finite [IsAlgClosed C] (hq : 2 ≤ q) (qn : (q : C) ≠ 0) (A : C[X]) {N J : ℕ}
    (hN : pd (rf (X * derivative A) / rf A) / (q - 1) ≤ N) (hJ : N < q ^ J) (S : Finset C)
    (hS : ∀ s, s ≠ 0 → (rf (X * derivative A) / rf A).denom.eval s = 0 → s ∈ S) (n : ℕ) :
    let R := denominator (orbitSet S q J) N
    (∃ f : RatFunc C, (q : RatFunc C) * sig q f - f = rf (X * derivative A) / rf A + (n : RatFunc C)) ↔
      ∃ c : ℕ → C, ∑ j ∈ range (R.natDegree + N + 1),
        rf (Polynomial.C (c j)) * ((q : RatFunc C) * sig q (rf (X ^ j) / rf R) - rf (X ^ j) / rf R) =
          rf (X * derivative A) / rf A + (n : RatFunc C) := by
  intro R
  set T := rf (X * derivative A) / rf A with hT
  set w := rf (Polynomial.C (q : C)⁻¹) with hw
  have cast (k : ℕ) : (k : RatFunc C) = rf (Polynomial.C (k : C)) := by
    rw [rf_eq, map_natCast, map_natCast]
  have qw : (q : RatFunc C) * w = 1 := by
    rw [cast, hw, rf_eq, rf_eq, ← map_mul, ← map_mul, mul_inv_cancel₀ qn, map_one, map_one]
  have den (a : C) : (rf (Polynomial.C a)).denom = 1 := RatFunc.denom_algebraMap _
  have H := affine_finite hq qn (Polynomial.C (q : C)⁻¹) (w * (T + (n : RatFunc C))) (N := N) (J := J) (by
    refine (Nat.div_le_div_right ?_).trans hN
    rw [pd_const, zero_add]
    refine (pd_mul_le _ _).trans ?_
    rw [hw, pd_const, zero_add, cast]
    refine (pd_add_le _ _).trans ?_
    rw [pd_const, add_zero]) hJ S fun s s0 hs => hS s s0 (by
      have h1 := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd _ _) hs
      rw [hw, den, one_mul, cast] at h1
      have h2 := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd _ _) h1
      rwa [den, mul_one] at h2)
  have mulq (a b : RatFunc C) : a = w * b ↔ (q : RatFunc C) * a = b :=
    ⟨fun h => by rw [h, ← mul_assoc, qw, one_mul], fun h => by rw [← h, ← mul_assoc, mul_comm w, qw, one_mul]⟩
  refine Iff.trans (exists_congr fun f => ?_) (H.trans (exists_congr fun c => ?_))
  · change _ ↔ sig q f = w * f + w * (T + (n : RatFunc C))
    constructor
    · intro h
      linear_combination w * h - sig q f * qw
    · intro h
      linear_combination (q : RatFunc C) * h + (f + (T + (n : RatFunc C))) * qw
  · rw [mulq, mul_sum]
    refine Eq.congr_left (sum_congr rfl fun j _ => ?_)
    linear_combination (-(rf (Polynomial.C (c j)) * (rf (X ^ j) / rf R))) * qw

variable {ℓ : ℕ} [hp : Fact ℓ.Prime] [CharP C ℓ]

/-- The second right hand side at `u = u₀ + c`. -/
theorem second_side (hq : 0 < q) (W u₀ : RatFunc C) (c : C) :
    W * (u₀ + rf (Polynomial.C c) - sig q (u₀ + rf (Polynomial.C c)) ^ ℓ) =
      W * (u₀ - sig q u₀ ^ ℓ + rf (Polynomial.C (c - c ^ ℓ))) := by
  have h1 : rf (Polynomial.C (c - c ^ ℓ)) = rf (Polynomial.C c) - rf (Polynomial.C c) ^ ℓ := by
    simp only [rf_eq, map_sub, map_pow]
  have h2 : (sig q u₀ + rf (Polynomial.C c)) ^ ℓ = sig q u₀ ^ ℓ + rf (Polynomial.C c) ^ ℓ := by
    have : CharP (RatFunc C) ℓ := charP_of_injective_algebraMap (algebraMap C (RatFunc C)).injective ℓ
    exact add_pow_char _ _ _
  rw [sig_add hq, sig_const hq, h1, h2]
  ring

omit [CharP C ℓ] in
/-- `c - c^ℓ` runs over `C`. -/
theorem const_range [IsAlgClosed C] (η : C) : ∃ c : C, c - c ^ ℓ = η := by
  have h2 := hp.out.two_le
  let P : C[X] := X ^ ℓ + (Polynomial.C η - X)
  have low : (Polynomial.C η - X : C[X]).degree < (ℓ : ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < ℓ))
    · rw [degree_X]
      exact_mod_cast (by omega : 1 < ℓ)
  have deg : P.degree = (ℓ : ℕ) := by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (by rw [deg]; exact_mod_cast hp.out.ne_zero)
  refine ⟨c, ?_⟩
  simp only [P, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hc
  linear_combination -hc

/-- **(R2)(a), the second right hand side.** Let `u₀` solve `σu - u = T`. Then, as `u` runs over the solutions, the right
hand side `W (u - (σu)^ℓ)` runs over `W (u₀ - (σu₀)^ℓ + η)` with arbitrary `η ∈ C`. Here `T = D/A` and `W = B/A`. -/
theorem second_side_range [IsAlgClosed C] (hq : 2 ≤ q) {T u₀ : RatFunc C} (W : RatFunc C) (h₀ : sig q u₀ - u₀ = T) :
    {V : RatFunc C | ∃ u, sig q u - u = T ∧ V = W * (u - sig q u ^ ℓ)} =
      {V | ∃ η : C, V = W * (u₀ - sig q u₀ ^ ℓ + rf (Polynomial.C η))} := by
  ext V
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨c, hc⟩ := sig_fixed hq (f := u - u₀) (by rw [sig_sub (by omega)]; linear_combination hu - h₀)
    obtain rfl : u = u₀ + rf (Polynomial.C c) := by rw [← hc]; ring
    exact ⟨c - c ^ ℓ, second_side (by omega) W u₀ c⟩
  · rintro ⟨η, rfl⟩
    obtain ⟨c, rfl⟩ := const_range (ℓ := ℓ) η
    refine ⟨u₀ + rf (Polynomial.C c), ?_, (second_side (by omega) W u₀ c).symm⟩
    rw [sig_add (by omega), sig_const (by omega)]
    linear_combination h₀

/-- **(R2)(a) after solving for `u₀`**: the pair is soluble exactly when the second equation is soluble for some `η`. -/
theorem R2a_iff [IsAlgClosed C] (hq : 2 ≤ q) (A B D : C[X]) {u₀ : RatFunc C} (h₀ : sig q u₀ - u₀ = rf D / rf A) :
    (∃ u v : RatFunc C, sig q u - u = rf D / rf A ∧
        sig q v - rf A ^ (ℓ - 1) * v = rf B / rf A * (u - sig q u ^ ℓ)) ↔
      ∃ (η : C) (v : RatFunc C), sig q v - rf A ^ (ℓ - 1) * v =
        rf B / rf A * (u₀ - sig q u₀ ^ ℓ + rf (Polynomial.C η)) := by
  have H := Set.ext_iff.mp (second_side_range (ℓ := ℓ) hq (rf B / rf A) h₀)
  constructor
  · rintro ⟨u, v, hu, hv⟩
    obtain ⟨η, hη⟩ := (H _).mp ⟨u, hu, rfl⟩
    exact ⟨η, v, hv.trans hη⟩
  · rintro ⟨η, v, hv⟩
    obtain ⟨u, hu, e⟩ := (H _).mpr ⟨η, rfl⟩
    exact ⟨u, v, hu, hv.trans e⟩

/-- **(R2)(a) as a linear system**, with one common polar bound and `η` as a linear unknown. Let `u₀` solve the first
equation, `W = B/A` and `V₁ = W (u₀ - (σu₀)^ℓ)`. The pair is soluble exactly when there are `c_j, η ∈ C` with
`∑_j c_j (h_j(X^q) - A^{ℓ-1} h_j) - η W = V₁`, where `h_j = X^j / R`, `0 ≤ j ≤ deg R + N`. -/
theorem R2a_finite [IsAlgClosed C] (hq : 2 ≤ q) (qn : (q : C) ≠ 0) (A B D : C[X]) {u₀ : RatFunc C}
    (h₀ : sig q u₀ - u₀ = rf D / rf A) {N J : ℕ}
    (hN : (pd (rf (A ^ (ℓ - 1))) + (pd (rf B / rf A * (u₀ - sig q u₀ ^ ℓ)) + pd (rf B / rf A))) / (q - 1) ≤ N)
    (hJ : N < q ^ J) (S : Finset C)
    (hS : ∀ s, s ≠ 0 → (rf B / rf A * (u₀ - sig q u₀ ^ ℓ)).denom.eval s = 0 ∨ (rf B / rf A).denom.eval s = 0 → s ∈ S) :
    let R := denominator (orbitSet S q J) N
    (∃ u v : RatFunc C, sig q u - u = rf D / rf A ∧
        sig q v - rf A ^ (ℓ - 1) * v = rf B / rf A * (u - sig q u ^ ℓ)) ↔
      ∃ (c : ℕ → C) (η : C), ∑ j ∈ range (R.natDegree + N + 1),
          rf (Polynomial.C (c j)) * (sig q (rf (X ^ j) / rf R) - rf (A ^ (ℓ - 1)) * (rf (X ^ j) / rf R)) -
        rf (Polynomial.C η) * (rf B / rf A) = rf B / rf A * (u₀ - sig q u₀ ^ ℓ) := by
  intro R
  rw [R2a_iff hq A B D h₀]
  have pw : rf (A ^ (ℓ - 1)) = rf A ^ (ℓ - 1) := map_pow _ _ _
  have side (η : C) : rf B / rf A * (u₀ - sig q u₀ ^ ℓ + rf (Polynomial.C η)) =
      rf B / rf A * (u₀ - sig q u₀ ^ ℓ) + rf (Polynomial.C η) * (rf B / rf A) := by ring
  have step (η : C) : (∃ v, sig q v = rf (A ^ (ℓ - 1)) * v +
      (rf B / rf A * (u₀ - sig q u₀ ^ ℓ) + rf (Polynomial.C η) * (rf B / rf A))) ↔ _ :=
    affine_finite hq qn (A ^ (ℓ - 1)) _ (N := N) (J := J) (by
      refine (Nat.div_le_div_right (Nat.add_le_add_left ((pd_add_le _ _).trans (Nat.add_le_add_left ?_ _)) _)).trans hN
      refine (pd_mul_le _ _).trans ?_
      rw [pd_const, zero_add]) hJ S fun s s0 hs => hS s s0 (by
        have h1 := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd _ _) hs
        rw [eval_mul] at h1
        refine (mul_eq_zero.mp h1).imp_right fun h1 => ?_
        have h2 := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd _ _) h1
        have h3 : (rf (Polynomial.C η)).denom = 1 := RatFunc.denom_algebraMap _
        rwa [h3, one_mul] at h2)
  constructor
  · rintro ⟨η, v, hv⟩
    obtain ⟨c, hc⟩ := (step η).mp ⟨v, by rw [← side, ← hv, pw]; ring⟩
    exact ⟨c, η, by rw [hc]; ring⟩
  · rintro ⟨c, η, h⟩
    obtain ⟨v, hv⟩ := (step η).mpr ⟨c, by rw [← h]; ring⟩
    exact ⟨η, v, by rw [side, hv, pw]; ring⟩

end Affine

end CandidateII.Local.Residual
