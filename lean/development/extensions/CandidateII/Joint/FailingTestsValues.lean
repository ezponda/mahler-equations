import CandidateII.Joint.FailingTestsTools
import CandidateII.Joint.Conclusions

/-!
# Independence when a residual test fails

Article II, Section 5.4 (`sec:tests`): for each of the three families of `CandidateII.Joint.FailingTests`, which fail
exactly one residual test, both conclusions of the Main Theorem hold.

* `values_R1`, `values_R2`, `values_R3`: the values of the three families are triangular affine combinations of the values
  for the four inputs, so they are independent at every level.
* `independence_when_R1_fails`, `..._R2_fails`, `..._R3_fails`: both conclusions of the Main Theorem.
* `odd_levels`: the last remark of the section, for `U(z) = z/(1-z) + (1-z)U(z²) + U(z⁶)`.

Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Failing
open II105 II106 II177 PowerSeries

local instance primeThree'' : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section Families
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [NormedField Ω] [Algebra K Ω]

/-- The index of an observation. -/
def ix {I : Type} {G : I → Type} {N : I → Set (K × K)} (b : Block N) (g : G b.1)
    (n : {n : ℕ // 0 < n ∧ Nat.Coprime n 2}) (j r s : ℕ) : Index 2 G N := ⟨⟨b, g, n.val, j, r, s⟩, n.property⟩

omit [Field K] [CharZero K] in
theorem ix_eta {I : Type} {G : I → Type} {N : I → Set (K × K)} (z : Index 2 G N) :
    z = ix z.val.1 z.val.2.1 ⟨z.val.2.2.1, z.property⟩ z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2 := rfl

omit [CharZero K] in
theorem valAt_ix {I : Type} {G : I → Type} {N : I → Set (K × K)} (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    (H : ℕ) (b : Block N) (g : G b.1) (n : {n : ℕ // 0 < n ∧ Nat.Coprime n 2}) (j r s : ℕ) :
    II181.valAt (q := 2) N Ω α F H (ix b g n j r s) =
      sumAt Ω α (2 ^ H * n.val) (theta^[j] (hassePair r s (F b g))) := rfl

omit [CharZero K] in
/-- The values at the level `H` are the values at the point `α^(2^H)`. -/
theorem valAt_level {I : Type} {G : I → Type} {N : I → Set (K × K)} (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    (H : ℕ) : II181.valAt (q := 2) N Ω α F H = II181.valAt (q := 2) N Ω (α ^ 2 ^ H) F 0 := by
  funext z
  rw [ix_eta z, valAt_ix, valAt_ix, sumAt, sumAt]
  refine tsum_congr fun k => ?_
  rw [map_pow, ← pow_mul, pow_zero, one_mul, mul_assoc]

theorem base_levels (hb : BaseIndependence Ω K) {j : K →+* PadicAlgCl 3} {N : Unit → Set (K × K)}
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) {F : Block N → Fin 4 → Germ K}
    (sol : ∀ b g, solves base b.1 b.2.val g (F b g)) {α : K} (h0 : 0 < ‖algebraMap K Ω α‖)
    (h1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) : AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Fin 4) N Ω α F H) := by
  rw [valAt_level]
  refine hb j N hN F sol _ ?_ ?_
  · rw [map_pow, norm_pow]
    exact pow_pos h0 _
  · rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h1 (by positivity)

/-- Every node has solutions for the four inputs. -/
theorem base_solutions (N : Unit → Set (K × K)) : ∃ F : Block N → Fin 4 → Germ K,
    ∀ b g, solves base b.1 b.2.val g (F b g) := by
  choose F hF using fun (b : Block N) (g : Fin 4) =>
    (II107.unique base b.1 b.2.val g (by decide)).exists
  exact ⟨F, hF⟩

theorem base_converges {N : Unit → Set (K × K)} {F : Block N → Fin 4 → Germ K}
    (sol : ∀ b g, solves base b.1 b.2.val g (F b g)) {α : K} (h1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) (b : Block N)
    (g : Fin 4) (n : {n : ℕ // 0 < n ∧ Nat.Coprime n 2}) (j r s : ℕ) :
    Converges Ω α (2 ^ H * n.val) (theta^[j] (hassePair r s (F b g))) :=
  II181.valAtSummable base N α F sol (by decide) h1 H (ix b g n j r s)

/-! ### Failure of (R1) -/

/-- `z` times the solution for the second index is the solution `H_2` for the input `z²`. -/
theorem second_solution {v w : K} {f : Germ K} (h : solves twoIndices true (v, w) () f) :
    solves base () (v, w) 1 (coef K Polynomial.X * f) := by
  have h' := (solves_iff _ _ _ _ _ true v w () f).mp h
  refine (solves_iff _ _ _ _ _ () v w 1 _).mpr ⟨fun r s => ?_, ?_⟩
  · have e : hassePair r s (coef K Polynomial.X * f) = X * hassePair r s f := by
      simp [coef_apply, hassePair, coeff_C_mul]
    rw [e, coeff_zero_X_mul]
  · have e := h'.2
    simp only [map_mul, expand_coef, Polynomial.X_comp, Bool.cond_true, map_pow, map_sub, map_one, exponent,
      Matrix.cons_val_one, Matrix.cons_val_zero] at e ⊢
    linear_combination (coef K Polynomial.X) * e

/-- The first index of `twoIndices` is `base` with the input `z`. -/
theorem first_solution {v w : K} {f : Germ K} (h : solves twoIndices false (v, w) () f) :
    solves base () (v, w) 0 f := by
  have h' := (solves_iff _ _ _ _ _ false v w () f).mp h
  refine (solves_iff _ _ _ _ _ () v w 0 _).mpr ⟨h'.1, ?_⟩
  have e := h'.2
  simpa [exponent] using e

/-- The nodes of both indices together. -/
def bothNodes (N : Bool → Set (K × K)) : Unit → Set (K × K) := fun _ => N false ∪ N true

omit [Field K] [CharZero K] in
theorem mem_both {N : Bool → Set (K × K)} (i : Bool) {x : K × K} (h : x ∈ N i) : x ∈ bothNodes N () := by
  cases i
  · exact Or.inl h
  · exact Or.inr h

/-- The coordinate of `base` that corresponds to an observation of `twoIndices`. -/
def pairIndex {N : Bool → Set (K × K)} (z : Index 2 (fun _ : Bool => Unit) N) (j : ℕ) :
    Index 2 (fun _ : Unit => Fin 4) (bothNodes N) :=
  ix ⟨(), ⟨z.val.1.2.val, mem_both _ z.val.1.2.property⟩⟩ (cond z.val.1.1 1 0) ⟨z.val.2.2.1, z.property⟩ j
    z.val.2.2.2.2.1 z.val.2.2.2.2.2

omit [Field K] [CharZero K] in
theorem pairIndex_eq {N : Bool → Set (K × K)} {z z' : Index 2 (fun _ : Bool => Unit) N} {j j' : ℕ}
    (h : pairIndex z j = pairIndex z' j') : j = j' ∧
      (z.val.2.2.2.1 = z'.val.2.2.2.1 → z = z') := by
  obtain ⟨⟨⟨i, x⟩, g, n, a, r, s⟩, hn⟩ := z
  obtain ⟨⟨⟨i', x'⟩, g', n', a', r', s'⟩, hn'⟩ := z'
  simp only [pairIndex, ix, Subtype.mk.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨hx, hi, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨rfl, fun ha => ?_⟩
  have hi' : i = i' := by
    cases i <;> cases i' <;> simp_all
  subst hi'
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : a = a' := ha
  rfl

set_option maxHeartbeats 800000 in
/-- **Failure of (R1): independence at every level.** -/
theorem values_R1 [CompleteSpace Ω] (hb : BaseIndependence Ω K) {j : K →+* PadicAlgCl 3}
    {N : Bool → Set (K × K)} (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    {F : Block N → Unit → Germ K} (sol : ∀ b g, solves twoIndices b.1 b.2.val g (F b g)) {α : K}
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F H) := by
  classical
  obtain ⟨F₀, sol₀⟩ := base_solutions (bothNodes N)
  have hN₀ : ∀ c, ∀ x ∈ bothNodes N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1 := by
    rintro c x (hx | hx)
    · exact hN false x hx
    · exact hN true x hx
  have ind := base_levels hb hN₀ sol₀ h0 h1 H
  have hα : α ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at h0
    exact lt_irrefl _ h0
  let V₀ := II181.valAt (q := 2) (G := fun _ => Fin 4) (bothNodes N) Ω α F₀ H
  have uniq (x : K × K) (hx : x ∈ bothNodes N ()) (g : Fin 4) (f : Germ K) (hf : solves base () x g f) :
      F₀ ⟨(), ⟨x, hx⟩⟩ g = f :=
    (II107.unique base () x g (by decide)).unique (sol₀ ⟨(), ⟨x, hx⟩⟩ g) hf
  -- each value is a triangular combination of the values of `base` with the same labels and nodes
  have key (z : Index 2 (fun _ : Bool => Unit) N) : ∃ T : ℕ →₀ K, T z.val.2.2.2.1 ≠ 0 ∧
      (∀ i, z.val.2.2.2.1 < i → T i = 0) ∧
      II181.valAt (q := 2) N Ω α F H z = Finsupp.linearCombination K (fun i => V₀ (pairIndex z i)) T := by
    obtain ⟨⟨⟨i, x⟩, ⟨⟩, n, a, r, s⟩, hn⟩ := z
    let m := 2 ^ H * n
    cases i
    · refine ⟨Finsupp.single a 1, by simp, fun i hi => Finsupp.single_eq_of_ne hi.ne', ?_⟩
      rw [Finsupp.linearCombination_single, one_smul]
      have e := uniq x.val (mem_both false x.property) 0 _ (first_solution (sol ⟨false, x⟩ ()))
      change sumAt Ω α m (theta^[a] (hassePair r s (F ⟨false, x⟩ ()))) =
        sumAt Ω α m (theta^[a] (hassePair r s (F₀ ⟨(), ⟨x.val, _⟩⟩ 0)))
      rw [e]
    · let f := hassePair r s (F ⟨true, x⟩ ())
      have e := uniq x.val (mem_both true x.property) 1 _ (second_solution (sol ⟨true, x⟩ ()))
      have eh : hassePair r s (F₀ ⟨(), ⟨x.val, mem_both true x.property⟩⟩ 1) = X * f := by
        rw [e]
        simp [coef_apply, hassePair, coeff_C_mul, f]
      have cv (i : ℕ) : Converges Ω α m (theta^[i] f) :=
        II181.valAtSummable twoIndices N α F sol (by decide) h1 H (ix ⟨true, x⟩ () ⟨n, hn⟩ i r s)
      refine invert_triangular (fun i => V₀ (pairIndex ⟨⟨⟨true, x⟩, (), n, a, r, s⟩, hn⟩ i))
        (fun i => sumAt Ω α m (theta^[i] f)) (fun a i => (a.choose i : K) * α ^ m) (fun a => ?_)
        (fun a => ?_) a
      · rw [Nat.choose_self, Nat.cast_one, one_mul]
        exact pow_ne_zero _ hα
      · change sumAt Ω α m (theta^[a] (hassePair r s (F₀ ⟨(), ⟨x.val, _⟩⟩ 1))) = _
        rw [eh, theta_iterate_mul]
        simp only [theta_X]
        have c1 (i : ℕ) := converges_X_mul (cv i)
        have c2 (i : ℕ) := (c1 i).1.smul (a.choose i : K)
        rw [(converges_sum _ _ fun i _ => (c2 i).1).2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(c2 i).2, (c1 i).2, map_mul, mul_assoc]
  choose T d1 d2 d3 using key
  have injz (z : Index 2 (fun _ : Bool => Unit) N) : Function.Injective (pairIndex z) :=
    fun a b h => (pairIndex_eq h).1
  refine independent_of_triangular ind _ (fun z => pairIndex z z.val.2.2.2.1) (fun z => z.val.2.2.2.1)
    (fun _ => 0) (fun z => (T z).mapDomain (pairIndex z)) (fun z => ?_) (fun z z' h => ?_) (fun z => ?_)
  · change (T z).mapDomain (pairIndex z) (pairIndex z z.val.2.2.2.1) ≠ 0
    rw [Finsupp.mapDomain_apply_of_injective (injz z)]
    exact d1 z
  · change (T z').mapDomain (pairIndex z') (pairIndex z z.val.2.2.2.1) ≠ 0 at h
    by_cases hr : pairIndex z z.val.2.2.2.1 ∈ Set.range (pairIndex z')
    · obtain ⟨i, hi⟩ := hr
      rw [← hi, Finsupp.mapDomain_apply_of_injective (injz z')] at h
      obtain ⟨rfl, h2⟩ := pairIndex_eq hi
      rcases lt_trichotomy z.val.2.2.2.1 z'.val.2.2.2.1 with h3 | h3 | h3
      · exact Or.inr h3
      · exact Or.inl (h2 h3.symm)
      · exact absurd (d2 z' _ h3) h
    · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ hr) h
  · rw [map_zero, zero_add, Finsupp.linearCombination_mapDomain]
    exact d3 z

/-! ### Failure of (R2) -/

/-- The solution of `dilated` is `H_1(z³)`. -/
theorem dilated_solution {v w : K} {f : Germ K} (h : solves base () (v, w) 0 f) :
    solves dilated () (v, w) () (expandParameters 3 (by decide) f) := by
  have h' := (solves_iff _ _ _ _ _ () v w 0 f).mp h
  refine (solves_iff _ _ _ _ _ () v w () _).mpr ⟨fun r s => ?_, ?_⟩
  · rw [hasse_expandParameters, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff_apply]
    exact h'.1 r s
  · have e := congrArg (expandParameters 3 (by decide)) h'.2
    simp only [map_sub, map_add, map_mul, expand_coef, expand_cst, expand_eta, expand_u, expand_expand,
      Nat.reduceMul, exponent, Matrix.cons_val_zero, map_one, Polynomial.X_comp,
      pow_one, map_pow] at e ⊢
    exact e

omit [CharZero K] in
theorem triple_odd {n : ℕ} (h : 0 < n ∧ Nat.Coprime n 2) : 0 < n * 3 ∧ Nat.Coprime (n * 3) 2 :=
  ⟨by omega, Nat.Coprime.mul_left h.2 (by decide)⟩

/-- **Failure of (R2): independence at every level.** The derivative of order `j` at the label `n` is `3^j` times that of
`H_1` at the label `3n`. -/
theorem values_R2 (hb : BaseIndependence Ω K) {j : K →+* PadicAlgCl 3}
    {N : Unit → Set (K × K)} (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    {F : Block N → Unit → Germ K} (sol : ∀ b g, solves dilated b.1 b.2.val g (F b g)) {α : K}
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F H) := by
  obtain ⟨F₀, sol₀⟩ := base_solutions N
  have ind := base_levels hb hN sol₀ h0 h1 H
  let e : Index 2 (fun _ : Unit => Unit) N → Index 2 (fun _ : Unit => Fin 4) N := fun z =>
    ix z.val.1 0 ⟨z.val.2.2.1 * 3, triple_odd z.property⟩ z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2
  have einj : Function.Injective e := by
    rintro ⟨⟨b, g, n, a, r, s⟩, hn⟩ ⟨⟨b', g', n', a', r', s'⟩, hn'⟩ h
    simp only [e, ix, Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, h2, rfl, rfl, rfl⟩ := h
    obtain rfl : n = n' := by omega
    rfl
  have ne3 (a : ℕ) : (3 : K) ^ a ≠ 0 := pow_ne_zero a three_ne_zero
  refine independent_of_triangular ind _ e (fun _ => 0) (fun _ => 0)
    (fun z => Finsupp.single (e z) ((3 : K) ^ z.val.2.2.2.1)) (fun z => ?_) (fun z z' h => ?_) (fun z => ?_)
  · rw [Finsupp.single_eq_same]
    exact ne3 _
  · left
    by_contra hne
    exact h (Finsupp.single_eq_of_ne fun h2 => hne (einj h2).symm)
  · obtain ⟨⟨⟨⟨⟩, x⟩, ⟨⟩, n, a, r, s⟩, hn⟩ := z
    have eF : F ⟨(), x⟩ () = expandParameters 3 (by decide) (F₀ ⟨(), x⟩ 0) :=
      (II107.unique dilated () x.val () (by decide)).unique (sol ⟨(), x⟩ ())
        (dilated_solution (sol₀ ⟨(), x⟩ 0))
    rw [map_zero, zero_add, Finsupp.linearCombination_single, Algebra.smul_def]
    change sumAt Ω α (2 ^ H * n) (theta^[a] (hassePair r s (F ⟨(), x⟩ ()))) = algebraMap K Ω (3 ^ a) *
      sumAt Ω α (2 ^ H * (n * 3)) (theta^[a] (hassePair r s (F₀ ⟨(), x⟩ 0)))
    rw [eF, hasse_expandParameters, theta_iterate_expand, ← mul_assoc (2 ^ H) n 3,
      ← sumAt_expand α (2 ^ H * n) 3 (by decide), Nat.cast_ofNat, sumAt, sumAt, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [coeff_C_mul, map_mul, mul_assoc]

/-! ### Failure of (R3) -/

/-- The identity of Section 5.4 (consequences.tex, the case in which (R3) fails; `sec:tests:R3`):
`H_g = z + 3 H_4 + w H_2 + (v - 1) H_6`, with the parameters `v + u`, `w + η`. -/
theorem dependent_solution {v w : K} {f₁ f₂ f₃ : Germ K} (h₁ : solves base () (v, w) 1 f₁)
    (h₂ : solves base () (v, w) 2 f₂) (h₃ : solves base () (v, w) 3 f₃) :
    solves dependent () (v, w) ()
      (coef K Polynomial.X + cst 3 * f₂ + (cst w + X) * f₁ + (cst (v - 1) + C X) * f₃) := by
  have g₁ := (solves_iff _ _ _ _ _ () v w 1 f₁).mp h₁
  have g₂ := (solves_iff _ _ _ _ _ () v w 2 f₂).mp h₂
  have g₃ := (solves_iff _ _ _ _ _ () v w 3 f₃).mp h₃
  refine (solves_iff _ _ _ _ _ () v w () _).mpr ⟨(vanish_iff _).mpr ?_, ?_⟩
  · have z₁ := (vanish_iff f₁).mp g₁.1
    have z₂ := (vanish_iff f₂).mp g₂.1
    have z₃ := (vanish_iff f₃).mp g₃.1
    rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, z₁, z₂, z₃]
    simp [coef_apply]
  · have e₁ := g₁.2
    have e₂ := g₂.2
    have e₃ := g₃.2
    have c1 : cst (v - 1) = cst v - 1 := by simp [cst]
    have c3 : (cst 3 : Germ K) = 3 := by rw [cst, map_ofNat, map_ofNat, map_ofNat]
    have c3' : coef K 3 = 3 := map_ofNat (coef K) 3
    simp only [map_add, map_sub, map_mul, map_pow, map_one, expand_coef, expand_cst, expand_eta, expand_u,
      Polynomial.X_comp, c1, c3, c3', map_ofNat, exponent, Matrix.cons_val] at e₁ e₂ e₃ ⊢
    linear_combination 3 * e₂ + (cst w + X) * e₁ + (cst v - 1 + C X) * e₃

set_option maxHeartbeats 800000 in
/-- **Failure of (R3): independence at every level.** The coordinates for `H_4` give the submatrix `3I`. -/
theorem values_R3 [CompleteSpace Ω] (hb : BaseIndependence Ω K) {j : K →+* PadicAlgCl 3}
    {N : Unit → Set (K × K)} (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    {F : Block N → Unit → Germ K} (sol : ∀ b g, solves dependent b.1 b.2.val g (F b g)) {α : K}
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) (H : ℕ) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F H) := by
  classical
  obtain ⟨F₀, sol₀⟩ := base_solutions N
  have ind := base_levels hb hN sol₀ h0 h1 H
  let V₀ := II181.valAt (q := 2) (G := fun _ => Fin 4) N Ω α F₀ H
  let at' (g : Fin 4) (z : Index 2 (fun _ : Unit => Unit) N) (r s : ℕ) : Index 2 (fun _ : Unit => Fin 4) N :=
    ix z.val.1 g ⟨z.val.2.2.1, z.property⟩ z.val.2.2.2.1 r s
  let e : Index 2 (fun _ : Unit => Unit) N → Index 2 (fun _ : Unit => Fin 4) N := fun z =>
    at' 2 z z.val.2.2.2.2.1 z.val.2.2.2.2.2
  have einj : Function.Injective e := by
    rintro ⟨⟨b, g, n, a, r, s⟩, hn⟩ ⟨⟨b', g', n', a', r', s'⟩, hn'⟩ h
    simp only [e, at', ix, Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl, rfl, rfl⟩ := h
    rfl
  have other (g : Fin 4) (hg : g ≠ 2) (z z' r s) : at' g z r s ≠ e z' := by
    intro h
    apply hg
    have h2 := congrArg (fun y : Index 2 (fun _ : Unit => Fin 4) N => (y.val.2.1 : Fin 4)) h
    exact h2
  let T : Index 2 (fun _ : Unit => Unit) N → (Index 2 (fun _ : Unit => Fin 4) N →₀ K) := fun z =>
    let r := z.val.2.2.2.2.1
    let s := z.val.2.2.2.2.2
    Finsupp.single (e z) 3 + Finsupp.single (at' 1 z r s) z.val.1.2.val.2 +
      (if 0 < s then Finsupp.single (at' 1 z r (s - 1)) 1 else 0) +
      Finsupp.single (at' 3 z r s) (z.val.1.2.val.1 - 1) +
      (if 0 < r then Finsupp.single (at' 3 z (r - 1) s) 1 else 0)
  have Te (z z') : T z' (e z) = Finsupp.single (e z') (3 : K) (e z) := by
    have h1' (r s) (c : K) : Finsupp.single (at' 1 z' r s) c (e z) = 0 :=
      Finsupp.single_eq_of_ne (other 1 (by decide) z' z r s).symm
    have h3' (r s) (c : K) : Finsupp.single (at' 3 z' r s) c (e z) = 0 :=
      Finsupp.single_eq_of_ne (other 3 (by decide) z' z r s).symm
    simp only [T, Finsupp.add_apply, h1', h3']
    split_ifs <;> simp [h1', h3']
  refine independent_of_triangular ind _ e (fun _ => 0)
    (fun z => if z.val.2.2.2.2.1 = 0 ∧ z.val.2.2.2.2.2 = 0 then α ^ (2 ^ H * z.val.2.2.1) else 0) T
    (fun z => ?_) (fun z z' h => ?_) (fun z => ?_)
  · rw [Te, Finsupp.single_eq_same]
    exact three_ne_zero
  · left
    by_contra hne
    rw [Te] at h
    exact h (Finsupp.single_eq_of_ne fun h2 => hne (einj h2).symm)
  · obtain ⟨⟨⟨⟨⟩, ⟨⟨v, w⟩, hx⟩⟩, ⟨⟩, n, a, r, s⟩, hn⟩ := z
    let b : Block N := ⟨(), ⟨(v, w), hx⟩⟩
    let m := 2 ^ H * n
    have eF : F b () = coef K Polynomial.X + cst 3 * F₀ b 2 + (cst w + X) * F₀ b 1 +
        (cst (v - 1) + C X) * F₀ b 3 :=
      (II107.unique dependent () (v, w) () (by decide)).unique (sol b ())
        (dependent_solution (sol₀ b 1) (sol₀ b 2) (sol₀ b 3))
    have cv (g : Fin 4) (r s : ℕ) : Converges Ω α m (theta^[a] (hassePair r s (F₀ b g))) :=
      base_converges sol₀ h1 H b g ⟨n, hn⟩ a r s
    have hX : hassePair r s (coef K Polynomial.X) = if r = 0 ∧ s = 0 then X else 0 := by
      rcases r with _ | r <;> rcases s with _ | s <;> simp [coef_apply, hassePair, coeff_C]
    have hc (c : K) (f : Germ K) (r s) : hassePair r s (cst c * f) = C c * hassePair r s f := by
      simp [cst, hassePair, coeff_C_mul]
    have hη (f : Germ K) : hassePair r s (X * f) = if 0 < s then hassePair r (s - 1) f else 0 := by
      rcases s with _ | s <;> simp [hassePair, coeff_succ_X_mul]
    have hu (f : Germ K) : hassePair r s (C X * f) = if 0 < r then hassePair (r - 1) s f else 0 := by
      rcases r with _ | r <;> simp [hassePair, coeff_C_mul, coeff_succ_X_mul]
    have hadd (f g : Germ K) : hassePair r s (f + g) = hassePair r s f + hassePair r s g := by
      simp [hassePair]
    have exp : theta^[a] (hassePair r s (F b ())) =
        (if r = 0 ∧ s = 0 then X else 0) + C 3 * theta^[a] (hassePair r s (F₀ b 2)) +
          (C w * theta^[a] (hassePair r s (F₀ b 1)) +
            (if 0 < s then theta^[a] (hassePair r (s - 1) (F₀ b 1)) else 0)) +
          (C (v - 1) * theta^[a] (hassePair r s (F₀ b 3)) +
            (if 0 < r then theta^[a] (hassePair (r - 1) s (F₀ b 3)) else 0)) := by
      rw [eF, add_mul, add_mul]
      simp only [hadd, hc, hη, hu, hX, theta_add, theta_C_mul, apply_ite (theta^[a]), theta_X, theta_zero]
    have k0 : Converges Ω α m (if r = 0 ∧ s = 0 then (X : PowerSeries K) else 0) ∧
        sumAt Ω α m (if r = 0 ∧ s = 0 then (X : PowerSeries K) else 0) =
          algebraMap K Ω (if r = 0 ∧ s = 0 then α ^ m else 0) := by
      split_ifs
      · exact converges_X α m
      · simpa using converges_zero (Ω := Ω) α m
    have k1 : Converges Ω α m (if 0 < s then theta^[a] (hassePair r (s - 1) (F₀ b 1)) else 0) ∧
        sumAt Ω α m (if 0 < s then theta^[a] (hassePair r (s - 1) (F₀ b 1)) else 0) =
          if 0 < s then sumAt Ω α m (theta^[a] (hassePair r (s - 1) (F₀ b 1))) else 0 := by
      split_ifs
      · exact ⟨cv 1 r (s - 1), rfl⟩
      · exact converges_zero α m
    have k3 : Converges Ω α m (if 0 < r then theta^[a] (hassePair (r - 1) s (F₀ b 3)) else 0) ∧
        sumAt Ω α m (if 0 < r then theta^[a] (hassePair (r - 1) s (F₀ b 3)) else 0) =
          if 0 < r then sumAt Ω α m (theta^[a] (hassePair (r - 1) s (F₀ b 3))) else 0 := by
      split_ifs
      · exact ⟨cv 3 (r - 1) s, rfl⟩
      · exact converges_zero α m
    have a1 := (cv 1 r s).smul w
    have a2 := (cv 2 r s).smul 3
    have a3 := (cv 3 r s).smul (v - 1)
    have s1 := a1.1.add k1.1
    have s3 := a3.1.add k3.1
    have t1 := k0.1.add a2.1
    have t2 := t1.1.add s1.1
    have t3 := t2.1.add s3.1
    change sumAt Ω α m (theta^[a] (hassePair r s (F b ()))) = _
    rw [exp, t3.2, t2.2, t1.2, s1.2, s3.2, k0.2, k1.2, k3.2, a1.2, a2.2, a3.2]
    have lc (g : Fin 4) (r' s' : ℕ) (c : K) : Finsupp.linearCombination K V₀
        (Finsupp.single (ix b g ⟨n, hn⟩ a r' s') c) =
          algebraMap K Ω c * sumAt Ω α m (theta^[a] (hassePair r' s' (F₀ b g))) := by
      rw [Finsupp.linearCombination_single, Algebra.smul_def]
      rfl
    change _ = _ + Finsupp.linearCombination K V₀ (Finsupp.single (ix b 2 ⟨n, hn⟩ a r s) 3 +
      Finsupp.single (ix b 1 ⟨n, hn⟩ a r s) w +
      (if 0 < s then Finsupp.single (ix b 1 ⟨n, hn⟩ a r (s - 1)) 1 else 0) +
      Finsupp.single (ix b 3 ⟨n, hn⟩ a r s) (v - 1) +
      (if 0 < r then Finsupp.single (ix b 3 ⟨n, hn⟩ a (r - 1) s) 1 else 0))
    simp only [map_add, lc, apply_ite (Finsupp.linearCombination K V₀), map_zero, map_one, one_mul]
    ring

end Families

section Results
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
/-- Both conclusions of the Main Theorem follow from independence at all levels. -/
theorem conclusions_of_levels {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {I : Type}
    {G : I → Type} (t : Data 3 2 I G) (N : I → Set (K × K)) {j : K →+* PadicAlgCl 3}
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (st : Standing (AlgebraicClosure (ZMod 3)) t)
    {F : ∀ b : Block N, G b.1 → Germ K} (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) {α : K}
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1)
    (ind : ∀ H, AlgebraicIndependent K (II181.valAt (q := 2) N Ω α F H)) :
    AlgebraicIndependent K (II181.valAt (q := 2) N Ω α F 0) ∧ Conclusions t N Ω α F := by
  refine ⟨ind 0, ?_⟩
  apply conclusions_of_independence t N Ω (by decide) (by decide) _ _ h0 h1 sol
  · intro H
    let f : II107.Good t N α H → Index 2 G N := fun u => u.val
    have hf : Function.Injective f := Subtype.val_injective
    exact (ind H).comp f hf
  · intro i e
    have h := st i
    simp [e, red] at h
  · exact fun i x hx => parameter_ne_zero (hN i x hx).1

/-- **Failure of (R1), Section 5.4**: for the two indices with solutions `H_1(z)` and `z⁻¹H_2(z)`, for which (R1) fails
(`only_R1_fails`), all values at odd labels are independent and both conclusions of the Main Theorem hold. `N` gives the
permitted nodes of the two indices.

Uses: OpenAI library (through Theorem A.1). -/
theorem independence_when_R1_fails [Algebra K ℂ] (j : K →+* PadicAlgCl 3) (N : Bool → Set (K × K))
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (F : Block N → Unit → Germ K)
    (sol : ∀ b g, solves twoIndices b.1 b.2.val g (F b g)) (α : K) (h0 : 0 < ‖algebraMap K ℂ α‖)
    (h1 : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N ℂ α F 0) ∧ Conclusions twoIndices N ℂ α F :=
  conclusions_of_levels twoIndices N hN (only_R1_fails _).1 sol h0 h1
    (values_R1 base_complex hN sol h0 h1)

/-- `independence_when_R1_fails` at a finite place. Uses: OpenAI library. -/
theorem independence_when_R1_fails_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω] (j : K →+* PadicAlgCl 3)
    (N : Bool → Set (K × K)) (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : Block N → Unit → Germ K) (sol : ∀ b g, solves twoIndices b.1 b.2.val g (F b g)) (α : K)
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F 0) ∧ Conclusions twoIndices N Ω α F :=
  conclusions_of_levels twoIndices N hN (only_R1_fails _).1 sol h0 h1
    (values_R1 (base_finite (p := p)) hN sol h0 h1)

/-- **Failure of (R2), Section 5.4**: for the solution `H_1(z³)`, for which (R2) fails (`only_R2_fails`), all values at odd
labels are independent and both conclusions of the Main Theorem hold.

Uses: OpenAI library (through Theorem A.1). -/
theorem independence_when_R2_fails [Algebra K ℂ] (j : K →+* PadicAlgCl 3) (N : Unit → Set (K × K))
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (F : Block N → Unit → Germ K)
    (sol : ∀ b g, solves dilated b.1 b.2.val g (F b g)) (α : K) (h0 : 0 < ‖algebraMap K ℂ α‖)
    (h1 : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N ℂ α F 0) ∧ Conclusions dilated N ℂ α F :=
  conclusions_of_levels dilated N hN (only_R2_fails _).1 sol h0 h1 (values_R2 base_complex hN sol h0 h1)

/-- `independence_when_R2_fails` at a finite place. Uses: OpenAI library. -/
theorem independence_when_R2_fails_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω] (j : K →+* PadicAlgCl 3)
    (N : Unit → Set (K × K)) (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : Block N → Unit → Germ K) (sol : ∀ b g, solves dilated b.1 b.2.val g (F b g)) (α : K)
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F 0) ∧ Conclusions dilated N Ω α F :=
  conclusions_of_levels dilated N hN (only_R2_fails _).1 sol h0 h1
    (values_R2 (base_finite (p := p)) hN sol h0 h1)

/-- **Failure of (R3), Section 5.4**: for the input `z - z² + z³ + 3z⁴ - z⁶`, for which (R3) fails (`only_R3_fails`), all
values at odd labels are independent and both conclusions of the Main Theorem hold.

Uses: OpenAI library (through Theorem A.1). -/
theorem independence_when_R3_fails [Algebra K ℂ] (j : K →+* PadicAlgCl 3) (N : Unit → Set (K × K))
    (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (F : Block N → Unit → Germ K)
    (sol : ∀ b g, solves dependent b.1 b.2.val g (F b g)) (α : K) (h0 : 0 < ‖algebraMap K ℂ α‖)
    (h1 : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N ℂ α F 0) ∧ Conclusions dependent N ℂ α F :=
  conclusions_of_levels dependent N hN (only_R3_fails _).1 sol h0 h1 (values_R3 base_complex hN sol h0 h1)

/-- `independence_when_R3_fails` at a finite place. Uses: OpenAI library. -/
theorem independence_when_R3_fails_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω] (j : K →+* PadicAlgCl 3)
    (N : Unit → Set (K × K)) (hN : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : Block N → Unit → Germ K) (sol : ∀ b g, solves dependent b.1 b.2.val g (F b g)) (α : K)
    (h0 : 0 < ‖algebraMap K Ω α‖) (h1 : ‖algebraMap K Ω α‖ < 1) :
    AlgebraicIndependent K (II181.valAt (q := 2) (G := fun _ => Unit) N Ω α F 0) ∧ Conclusions dependent N Ω α F :=
  conclusions_of_levels dependent N hN (only_R3_fails _).1 sol h0 h1
    (values_R3 (base_finite (p := p)) hN sol h0 h1)

/-- **The last remark of Section 5.4** (`sec:tests:levels`): for `U(z) = z/(1-z) + (1-z)U(z²) + U(z⁶)` and an algebraic
`α`, `0 < |α| < 1`, the values of `U` at the odd powers of `α` are independent, those of `U(z²)` at the same powers are
independent, and the two lists together are dependent.

Uses: OpenAI library (through Theorem A.1). -/
theorem odd_levels {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (Metric.ball 0 1)) (hU0 : U 0 = 0)
    (eqU : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6)) {α : ℂ}
    (alg : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1) :
    AlgebraicIndependent Bridge.Qbar (fun n : {n : ℕ // Odd n} => U (α ^ n.val)) ∧
    AlgebraicIndependent Bridge.Qbar (fun n : {n : ℕ // Odd n} => U ((α ^ n.val) ^ 2)) ∧
    ¬ AlgebraicIndependent Bridge.Qbar (fun u : Bool × {n : ℕ // Odd n} =>
      cond u.1 (U ((α ^ u.2.val) ^ 2)) (U (α ^ u.2.val))) := by
  have one (β : ℂ) (a1 : IsAlgebraic ℚ β) (a2 : β ≠ 0) (a3 : ‖β‖ < 1) :
      AlgebraicIndependent Bridge.Qbar (fun n : {n : ℕ // Odd n} => U (β ^ n.val)) := by
    have h := Bridge.cor11_holomorphic (q := 2) Nat.prime_three (by decide) (by decide) hU hU0 eqU a1 a2 a3
    exact h.comp (fun n : {n : ℕ // Odd n} => ((⟨n.val, n.property.pos, n.property.coprime_two_right⟩ :
      Bridge.CoprimeLabel 2), 0)) (fun a b e => Subtype.ext
        (congrArg (fun u : Bridge.CoprimeLabel 2 × ℕ => u.1.val) e))
  refine ⟨one α alg hα0 hα1, ?_, fun h => ?_⟩
  · have h2 := one (α ^ 2) (alg.pow 2) (pow_ne_zero 2 hα0) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hα1 two_ne_zero)
    convert h2 using 2
    ring_nf
  · -- `U(α) - (1 - α) U(α²) - U(α⁶) = α/(1 - α)`
    let a : Bridge.Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
    let o1 : {n : ℕ // Odd n} := ⟨1, odd_one⟩
    let o3 : {n : ℕ // Odd n} := ⟨3, by decide⟩
    let P : MvPolynomial (Bool × {n : ℕ // Odd n}) Bridge.Qbar :=
      MvPolynomial.X (false, o1) - MvPolynomial.C (1 - a) * MvPolynomial.X (true, o1) -
        MvPolynomial.X (true, o3) - MvPolynomial.C (a / (1 - a))
    have e1 := eqU α hα1
    have hP : P = 0 := by
      apply (algebraicIndependent_iff.mp h) P
      simp only [P, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Bool.cond_true, Bool.cond_false, o1, o3,
        pow_one, ← pow_mul, Nat.reduceMul]
      have ha : algebraMap Bridge.Qbar ℂ a = α := rfl
      rw [map_div₀, map_sub, map_one, ha]
      linear_combination e1
    have h2 : (1 : Bridge.Qbar) - a / (1 - a) = 0 := by
      simpa [P] using congrArg (MvPolynomial.eval fun x => cond x.1 0 1) hP
    have h3 : a / (1 - a) = 0 := by
      simpa [P] using congrArg (MvPolynomial.eval fun _ => 0) hP
    rw [h3, sub_zero] at h2
    exact one_ne_zero h2

end Results
end CandidateII.Joint.Failing
