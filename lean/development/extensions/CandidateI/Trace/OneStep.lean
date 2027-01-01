import CandidateI.Trace.Slopes
import CandidateI.ZeroSlope
import CandidateI.PrincipalNotation
import Exact.PositiveContact
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Lemma 5.6 (`onestepfixed`): one elimination step on the space fixed by rotations

Article I, `orders.tex`, "Elimination on the fixed space". The list is `y` (slow, slope smaller
than `σ`) together with `f_*` (fast, every nonzero combination of slope `σ`). A polynomial
`P ∈ K[z, Y, X]` of `z`-degree at most `h`, tuple degree at most `D` and positive degree in the
fast variables `X` is replaced by `P'` with strictly smaller leading `X`-monomial in graded
lexicographic order, `z`-degree at most `C_D (h + 1)`, tuple degree at most `2 D`, and
`ord₀ P'(z, y, f_*) ≥ ord₀ P(z, y, f_*)`.

As printed, `P' = E^D (a · gP - ga · P)` for a rotation `g = g_ξ` and the leading coefficient
`a(z, Y)` of `P` (`crossTwist` is `a · gP - ga · P` after substituting `Y = y`).

* `Moves p y f`: some rotation, whose increments have a common denominator of degree `O(h + 1)`,
  gives `a · gP - ga · P ≠ 0` for every `P` of positive fast degree with coefficients of
  `z`-degree at most `h`. This is the paragraph "Excluding invariance".
* `moves_positive`: at positive slope, from Lemma 5.5 (`positiveStep`, `crossNonzero`).
* `moves_zero`: at slope zero, from the order argument of `ZeroSlope.zeroSlope_rot`; there are no
  slow variables (`no_slow`).
* `step_of_moves`: the cancellation of the leading monomial and the degree bounds.
* `one_step`: the printed statement.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial Finset Real
open I4Contacto (Expn logWeight FastList Slow Growth)
open I4Base.Operators (action action_zero action_clear symbolClass)
open scoped Classical

namespace CandidateI.Trace.OneStep

noncomputable section

/-! ### Polynomials in the two groups of variables -/

section Two
variable {Y I : Type} [Fintype Y]

/-- `K[z, Y][X]`; the variable `none` is `z`. -/
abbrev TwoLevel (Y I : Type) := MvPolynomial I (MvPolynomial (Option Y) K)

/-- The `z`-degree is at most `h` and the total degree in `(Y, X)` is at most `D`. -/
def Bounded (h D : ℕ) (P : TwoLevel Y I) : Prop :=
  ∀ m, ∀ k ∈ (P.coeff m).support, k none ≤ h ∧ (∑ j, k (some j)) + m.degree ≤ D

omit [Fintype Y] in
/-- Substitution of the slow functions for `Y`. -/
def atSlow (y : Y → Series) (P : TwoLevel Y I) : GermPoly I :=
  MvPolynomial.map (aeval (assign PowerSeries.X y) : MvPolynomial (Option Y) K →ₐ[K] Series).toRingHom P

omit [Fintype Y] in
/-- `P(z, y, x)`. -/
def value (y : Y → Series) (x : I → Series) (P : TwoLevel Y I) : Series :=
  eval x (atSlow y P)

omit [Fintype Y] in
theorem coeff_atSlow (y : Y → Series) (P : TwoLevel Y I) (m : I →₀ ℕ) :
    (atSlow y P).coeff m = aeval (assign PowerSeries.X y) (P.coeff m) := by
  unfold atSlow
  rw [MvPolynomial.coeff_map]
  rfl

theorem coeff_mem_slowSpace (y : Y → Series) {h D : ℕ} {P : TwoLevel Y I} (b : Bounded h D P)
    (m : I →₀ ℕ) : (atSlow y P).coeff m ∈ slowSpace y h (D - m.degree) := by
  refine ⟨P.coeff m, fun a ha => ?_, (coeff_atSlow y P m).symm⟩
  obtain ⟨h1, h2⟩ := b m a ha
  refine ⟨h1, ?_⟩
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  omega

theorem coeff_eq_zero_of_degree {h D : ℕ} {P : TwoLevel Y I} (b : Bounded h D P) {m : I →₀ ℕ}
    (hm : D < m.degree) : P.coeff m = 0 := by
  by_contra ne
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr ne
  have := (b m a ha).2
  omega

end Two

/-! ### Joint degrees after a rotation -/

section Cost
variable {Y I : Type} [Fintype Y] [Fintype I] {y : Y → Series} {x : I → Series}
variable {h H b D p : ℕ} {D₀ E : Series} {Q : GermPoly I} {g : Rot p}

omit [Fintype I] in
theorem sum_parts (bd : limited D Q) : ∑ j ∈ range (D + 1), homogeneousComponent j Q = Q := by
  ext1 m
  rw [coeff_sum]
  simp only [coeff_homogeneousComponent]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hm
    exact (bd m (by simpa using hm)).symm

/-- The coefficient of `X^r` in `E^D gP` has degree at most `D - |r|` in `Y`. -/
theorem twist_joint (hQ : ∀ m, Q.coeff m ∈ slowSpace y h (D - m.degree)) (bd : limited D Q)
    (slow : clearsAt g y H D₀) (fast : clearsAt g x b E) (r : I →₀ ℕ) :
    (D₀ ^ D * E ^ D) * (twist g x Q).coeff r ∈
      slowSpace y ((h + H * D + b * D) + (H * D + b * D)) (D - r.degree) := by
  have split : twist g x Q = ∑ j ∈ range (D + 1), twist g x (homogeneousComponent j Q) := by
    rw [← map_sum, sum_parts bd]
  rw [split, coeff_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro j hj
  have hjD : j ≤ D := by have := mem_range.mp hj; omega
  have lim : limited j (homogeneousComponent j Q) := by
    intro m hm
    rw [coeff_homogeneousComponent, ite_eq_right (by omega)]
  by_cases hr : j < r.degree
  · rw [twistTop g x lim r hr.le, lim r hr, map_zero, mul_zero]
    exact Submodule.zero_mem _
  · have pr : priced y h (D - j) (homogeneousComponent j Q) := by
      intro m
      rw [coeff_homogeneousComponent]
      split
      · rename_i hm
        rw [← hm]
        exact hQ m
      · exact Submodule.zero_mem _
    have t := twistCost pr lim slow fast r
    have s := ArticleI.slowMul (ArticleI.slowMul (slowPow (shortSlow slow.2.1 y) j)
      (slowPow (shortSlow fast.2.1 y) (D - j))) t
    have e : (D₀ ^ D * E ^ D) * (twist g x (homogeneousComponent j Q)).coeff r =
        (D₀ ^ j * E ^ (D - j)) *
          ((D₀ ^ (D - j) * E ^ j) * (twist g x (homogeneousComponent j Q)).coeff r) := by
      have e1 : D₀ ^ D = D₀ ^ j * D₀ ^ (D - j) := by rw [← pow_add, Nat.add_sub_cancel' hjD]
      have e2 : E ^ D = E ^ (D - j) * E ^ j := by rw [← pow_add, Nat.sub_add_cancel hjD]
      rw [e1, e2]
      ring
    rw [e]
    refine slowRaise s ?_ ?_
    · have a1 := Nat.mul_le_mul_left H hjD
      have a2 := Nat.mul_le_mul_left H (Nat.sub_le D j)
      have a3 := Nat.mul_le_mul_left b hjD
      have a4 := Nat.mul_le_mul_left b (Nat.sub_le D j)
      omega
    · simp only [zero_mul, zero_add]
      omega

omit [Fintype I] in
/-- The same bound for the rotated coefficient `g₀ a` of `X^m`. -/
theorem rotate_joint (hQ : ∀ m, Q.coeff m ∈ slowSpace y h (D - m.degree))
    (slow : clearsAt g y H D₀) (fast : shortZ b E) (m : I →₀ ℕ) :
    (D₀ ^ D * E ^ D) * rotate g (Q.coeff m) ∈
      slowSpace y ((h + H * D + b * D) + (H * D + b * D)) (D - m.degree) := by
  set k := D - m.degree with hk
  have hkD : k ≤ D := Nat.sub_le _ _
  have t := rotateSlow g slow (hQ m)
  rw [← hk] at t
  have s := ArticleI.slowMul (ArticleI.slowMul (slowPow (shortSlow slow.2.1 y) (D - k))
    (slowPow (shortSlow fast y) D)) t
  have e : (D₀ ^ D * E ^ D) * rotate g (Q.coeff m) =
      (D₀ ^ (D - k) * E ^ D) * (D₀ ^ k * rotate g (Q.coeff m)) := by
    have e1 : D₀ ^ D = D₀ ^ (D - k) * D₀ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkD]
    rw [e1]
    ring
  rw [e]
  refine slowRaise s ?_ ?_
  · have a1 := Nat.mul_le_mul_left H hkD
    have a2 := Nat.mul_le_mul_left H (Nat.sub_le D k)
    omega
  · simp only [zero_mul, zero_add]
    omega

end Cost

/-! ### The rotation that moves `P` -/

/-- Some rotation, with increments cleared at cost `O(h + 1)`, moves every polynomial of positive
fast degree whose coefficients have `z`-degree at most `h` (and slow degree at most `e`):
`a · gP - ga · P ≠ 0` for each coefficient `a` of a monomial of maximal degree. -/
def Moves {Y I : Type} (p : ℕ) (y : Y → Series) (x : I → Series) : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ h : ℕ, ∃ (g : Rot p) (D₀ E : Series),
    clearsAt g y (B * (h + 1)) D₀ ∧ clearsAt g x (B * (h + 1)) E ∧
    ∀ (d : ℕ) (P : GermPoly I), priced y h e P → limited (d + 1) P →
      ∀ m ∈ topSet (d + 1) P, crossTwist g x P m ≠ 0

section Positive
variable {Y I : Type} [Fintype Y] [Fintype I] {y : Y → Series} {x : I → Series} {p : ℕ}

theorem moves_positive (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (ly : LinearIndependent K (cl ∘ y)) (fx : ∀ i, x i ∈ fixedMod p)
    (step : positiveStep p y x) : Moves p y x := by
  intro e
  obtain ⟨B, N, choose⟩ := step (2 + e)
  refine ⟨(B + 1) * (N + 1), fun h => ?_⟩
  obtain ⟨g, D₀, E, slow, fast, test⟩ := choose (h + N) (by omega)
  have h1 : h + N + 1 ≤ (N + 1) * (h + 1) := by nlinarith
  have h2 : (B + 1) * (h + N + 1) ≤ (B + 1) * (N + 1) * (h + 1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h1
  have h3 : (B + 1) * (h + N + 1) = B * (h + N + 1) + (h + N + 1) := by ring
  refine ⟨g, D₀, E, clearsRaise slow (by omega), clearsRaise fast (by omega), ?_⟩
  intro d P pr bd m hm
  exact crossNonzero hp fy ly fx slow (rowRaise test (by nlinarith)) pr bd hm

end Positive

section Zero
variable {Y I : Type} [Fintype I] {x : I → Series} {h d p : ℕ} {a : Series} {P : GermPoly I}
  {g : Rot p}

/-- Without slow variables the coefficients are polynomials in `z`. -/
theorem short_of_slow [IsEmpty Y] {y : Y → Series} {e : ℕ} {u : Series}
    (hu : u ∈ slowSpace y h e) : shortZ h u := by
  have : Fintype Y := Fintype.ofIsEmpty
  obtain ⟨Q, deg, rfl⟩ := hu
  rw [testExpansion]
  apply shortSum
  intro k hk
  refine ⟨Polynomial.C (Q.coeff k) * Polynomial.X ^ k none,
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (deg k hk).1, ?_⟩
  have one : ArticleI.powers y (fun i => k (some i)) = 1 := by simp [ArticleI.powers]
  rw [one, mul_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    PowerSeries.smul_eq_C_mul]

/-- The case of slope zero of the paragraph "Excluding invariance": if no identity
`∑ A_i Δ_ξ f_{*,i} = c - g₀ c` with `A_i` invariant and not all zero exists in degree `h`, then
an invariant `P/a` is a constant in the fast variables. -/
theorem invariant_constant
    (test : ∀ (A : I → Polynomial K) (a b : Polynomial K), a ≠ 0 → (∃ i, A i ≠ 0) →
      a.natDegree ≤ h → b.natDegree ≤ h → (∀ i, (A i).natDegree ≤ h) →
      (∀ i, rotate g (A i : Series) * a = (A i : Series) * rotate g (a : Series)) →
      ∑ i, (A i : Series) * rotate g (a : Series) * increment (x i) g =
        (b : Series) * rotate g (a : Series) - a * rotate g (b : Series) → False)
    (nz : a ≠ 0) (pa : shortZ h a) (pr : ∀ m, shortZ h (P.coeff m)) (bd : limited d P)
    (eq : C a * twist g x P = C (rotate g a) * P) : P = C (P.coeff 0) := by
  induction d generalizing P with
  | zero => exact limitedConstant bd
  | succ d ih =>
    have pd (i : I) (m : I →₀ ℕ) : shortZ h ((pderiv i P).coeff m) := by
      obtain ⟨N, hN, e⟩ := pr (m + Finsupp.single i 1)
      refine ⟨N * Polynomial.C ((m i : K) + 1), ?_, ?_⟩
      · exact (Polynomial.natDegree_mul_C_le _ _).trans hN
      · have c : (PowerSeries.C ((m i : K) + 1) : Series) = (m i : Series) + 1 := by
          rw [map_add, map_natCast, map_one]
        rw [coeff_pderiv, Polynomial.coe_mul, Polynomial.coe_C, e, c]
    have eqd (i : I) : C a * twist g x (pderiv i P) = C (rotate g a) * pderiv i P := by
      have v := congrArg (pderiv i) eq
      rwa [pderiv_C_mul, pderiv_C_mul, twistDeriv] at v
    have der (i : I) : pderiv i P = C ((pderiv i P).coeff 0) :=
      ih (pd i) (limitedDeriv bd i) (eqd i)
    have inv (i : I) : a * rotate g ((pderiv i P).coeff 0) =
        rotate g a * (pderiv i P).coeff 0 := by
      have v := eqd i
      rw [der i, twistC, ← C_mul, ← C_mul] at v
      simpa using C_injective _ _ v
    have v := congrArg (fun Q : GermPoly I => Q.coeff 0) eq
    simp only [coeff_C_mul] at v
    rw [affineTwist g x der] at v
    obtain ⟨a', ha', rfl⟩ := pa
    choose A hA eA using fun i => pd i 0
    obtain ⟨b, hb, eb⟩ := pr 0
    have a0 : a' ≠ 0 := fun z => nz (by rw [z, Polynomial.coe_zero])
    apply zeroPartials
    intro i
    by_contra ne
    refine test A a' b a0 ⟨i, fun z => ne ?_⟩ ha' hb hA (fun j => ?_) ?_
    · rw [der i, ← eA i, z, Polynomial.coe_zero, map_zero]
    · rw [eA j]
      linear_combination inv j
    · have t : ∑ j, (A j : Series) * rotate g (a' : Series) * increment (x j) g =
          a' * ∑ j, rotate g ((pderiv j P).coeff 0) * increment (x j) g := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [eA j]
        linear_combination -(increment (x j) g) * inv j
      rw [t, eb]
      linear_combination v

theorem moves_of_level [IsEmpty Y] {y : Y → Series} (B : ℕ)
    (level : ∀ h : ℕ, ∃ (g : Rot p) (E : Series), clearsAt g x (B * (h + 1)) E ∧
      ∀ (A : I → Polynomial K) (a b : Polynomial K), a ≠ 0 → (∃ i, A i ≠ 0) →
      a.natDegree ≤ h → b.natDegree ≤ h → (∀ i, (A i).natDegree ≤ h) →
      (∀ i, rotate g (A i : Series) * a = (A i : Series) * rotate g (a : Series)) →
      ∑ i, (A i : Series) * rotate g (a : Series) * increment (x i) g =
        (b : Series) * rotate g (a : Series) - a * rotate g (b : Series) → False) :
    Moves p y x := by
  intro e
  refine ⟨B, fun h => ?_⟩
  obtain ⟨g, E, fast, test⟩ := level h
  refine ⟨g, 1, E, ⟨one_ne_zero, ⟨1, by simp, Polynomial.coe_one⟩, fun i => isEmptyElim i⟩,
    fast, ?_⟩
  intro d P pr bd m hm z
  obtain ⟨mem, t⟩ := mem_filter.mp hm
  have ne : m ≠ 0 := by intro h0; simp [h0] at t
  have nz := mem_support_iff.mp mem
  have c := invariant_constant test nz (short_of_slow (pr m)) (fun k => short_of_slow (pr k)) bd
    (sub_eq_zero.mp z)
  apply nz
  conv => lhs; rw [c]
  rw [coeff_C, ite_eq_right (Ne.symm ne)]

end Zero

/-! ### Cancellation of the leading monomial -/

/-- An inclusion of the powers of `z` dividing two series gives an inequality of orders. -/
theorem order_le_order {u v : Series} (h : ∀ n, u ∈ precision n → v ∈ precision n) :
    u.order ≤ v.order := by
  apply PowerSeries.le_order
  intro i hi
  have h1 : u ∈ precision (i + 1) := by
    refine Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_iff.mpr fun j hj => ?_)
    exact PowerSeries.coeff_of_lt_order j
      (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ hj) hi)
  exact PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (h _ h1)) i (Nat.lt_succ_self i)

section Step
variable {Y I : Type} [Fintype Y] [Fintype I] [LinearOrder I] {y : Y → Series} {x : I → Series}
  {p : ℕ}

omit [Fintype Y] in
open MonomialOrder in
/-- Cancellation: a monomial of `a · gP - ga · P` is strictly smaller than the leading one. -/
theorem lt_of_cross_ne_zero {P : TwoLevel Y I} {g : Rot p} {d : ℕ}
    (hd : (degLex.degree P).degree = d + 1) {c : I →₀ ℕ}
    (ne : (crossTwist g x (atSlow y P) (degLex.degree P)).coeff c ≠ 0) :
    degLex.toSyn c < degLex.toSyn (degLex.degree P) := by
  by_contra! le
  have deg : d + 1 ≤ c.degree := by
    rw [← hd]
    exact Finsupp.DegLex.monotone_degree le
  have outside (k : I →₀ ℕ) (hk : degLex.toSyn (degLex.degree P) < degLex.toSyn k) :
      (atSlow y P).coeff k = 0 := by
    rw [coeff_atSlow, degLex.coeff_eq_zero_of_lt hk, map_zero]
  have lim : limited (d + 1) (atSlow y P) := by
    intro k hk
    apply outside
    by_contra! le'
    have : k.degree ≤ (degLex.degree P).degree := Finsupp.DegLex.monotone_degree le'
    omega
  apply ne
  rw [crossCoeff g x lim c deg]
  rcases le.lt_or_eq with lt | e
  · rw [outside c lt, map_zero, mul_zero, mul_zero, sub_zero]
  · rw [← degLex.toSyn.injective e]
    ring

open MonomialOrder in
/-- The elimination step, given a rotation that moves `P`. -/
theorem step_of_moves (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (ly : LinearIndependent K (cl ∘ y)) (mv : Moves p y x) (D : ℕ) :
    ∃ C_D : ℕ, ∀ (h : ℕ) (P : TwoLevel Y I), Bounded h D P → (∃ m ∈ P.support, m ≠ 0) →
      ∃ P' : TwoLevel Y I, P' ≠ 0 ∧
        degLex.toSyn (degLex.degree P') < degLex.toSyn (degLex.degree P) ∧
        Bounded (C_D * (h + 1)) (2 * D) P' ∧ (value y x P).order ≤ (value y x P').order := by
  obtain ⟨B, choose⟩ := mv D
  refine ⟨2 + 4 * (B * D), fun h P bdP ⟨m₁, hm₁, m₁0⟩ => ?_⟩
  have Pne : P ≠ 0 := fun z => by simp [z] at hm₁
  set m₀ := degLex.degree P with hm₀
  have top (k : I →₀ ℕ) (hk : k ∈ P.support) : k.degree ≤ m₀.degree :=
    Finsupp.DegLex.monotone_degree (degLex.le_degree hk)
  obtain ⟨d, hd⟩ : ∃ d, m₀.degree = d + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun z => m₁0 ?_
    have := top m₁ hm₁
    exact (Finsupp.degree_eq_zero_iff m₁).mp (by omega)
  have lead : P.coeff m₀ ≠ 0 := mem_support_iff.mp (degLex.degree_mem_support Pne)
  have nonzero (q : MvPolynomial (Option Y) K) (hq : q ≠ 0) :
      aeval (assign PowerSeries.X y) q ≠ 0 := fixedTest hp fy ly hq
  set Q := atSlow y P with hQ
  have joint : ∀ m, Q.coeff m ∈ slowSpace y h (D - m.degree) := coeff_mem_slowSpace y bdP
  have limD : limited D Q := fun m hm => by
    rw [hQ, coeff_atSlow, coeff_eq_zero_of_degree bdP hm, map_zero]
  have limd : limited (d + 1) Q := fun m hm => by
    rw [hQ, coeff_atSlow]
    by_cases hk : m ∈ P.support
    · have := top m hk
      omega
    · rw [notMem_support_iff.mp hk, map_zero]
  have mem : m₀ ∈ topSet (d + 1) Q := by
    refine mem_filter.mpr ⟨mem_support_iff.mpr ?_, hd⟩
    rw [hQ, coeff_atSlow]
    exact nonzero _ lead
  obtain ⟨g, D₀, E, slow, fast, moved⟩ := choose h
  have cross := moved d Q (fun m => slowRaise (joint m) le_rfl (Nat.sub_le _ _)) limd m₀ mem
  set Z : Series := D₀ ^ D * E ^ D with hZ
  have Z0 : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ slow.1) (pow_ne_zero _ fast.1)
  set R : GermPoly I := C Z * crossTwist g x Q m₀ with hR
  have R0 : R ≠ 0 := mul_ne_zero (C_ne_zero.mpr Z0) cross
  have limR : limited D R := clearLimited (crossLimited g x limD) _
  set T := (h + B * (h + 1) * D + B * (h + 1) * D) + (B * (h + 1) * D + B * (h + 1) * D) with hT
  have hT' : h + T = (2 + 4 * (B * D)) * (h + 1) - 2 := by
    have : (2 + 4 * (B * D)) * (h + 1) = h + T + 2 := by rw [hT]; ring
    omega
  have cost (r : I →₀ ℕ) :
      R.coeff r ∈ slowSpace y ((2 + 4 * (B * D)) * (h + 1)) (2 * D - r.degree) := by
    by_cases hr : D < r.degree
    · rw [limR r hr]
      exact Submodule.zero_mem _
    · have e : R.coeff r = Q.coeff m₀ * (Z * (twist g x Q).coeff r) -
          (Z * rotate g (Q.coeff m₀)) * Q.coeff r := by
        rw [hR, coeff_C_mul, crossTwist, coeff_sub, coeff_C_mul, coeff_C_mul]
        ring
      rw [e]
      have s1 := ArticleI.slowMul (joint m₀) (twist_joint joint limD slow fast r)
      have s2 := ArticleI.slowMul (rotate_joint joint slow fast.2.1 m₀) (joint r)
      rw [← hT] at s1 s2
      exact Submodule.sub_mem _ (slowRaise s1 (by omega) (by omega))
        (slowRaise s2 (by omega) (by omega))
  have lift (r : I →₀ ℕ) : ∃ q : MvPolynomial (Option Y) K,
      Degrees ((2 + 4 * (B * D)) * (h + 1)) (2 * D - r.degree) q ∧
      aeval (assign PowerSeries.X y) q = R.coeff r ∧ (R.coeff r = 0 → q = 0) := by
    by_cases z : R.coeff r = 0
    · exact ⟨0, by simp [Degrees], by rw [map_zero, z], fun _ => rfl⟩
    · obtain ⟨q, hq, e⟩ := cost r
      exact ⟨q, hq, e, fun z' => absurd z' z⟩
  choose q dq eq zq using lift
  set P' : TwoLevel Y I := ∑ r ∈ R.support, monomial r (q r) with hP'
  have cP' (r : I →₀ ℕ) : P'.coeff r = q r := by
    rw [hP', coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i hr
      exact (zq r (notMem_support_iff.mp hr)).symm
  have aP' : atSlow y P' = R := by
    ext1 r
    rw [coeff_atSlow, cP', eq]
  have P'0 : P' ≠ 0 := fun z => R0 (by rw [← aP', z, atSlow, map_zero])
  refine ⟨P', P'0, ?_, ?_, ?_⟩
  · have pos : degLex.toSyn 0 < degLex.toSyn m₀ := by
      rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
      left
      change (0 : I →₀ ℕ).degree < m₀.degree
      rw [map_zero, hd]
      omega
    rw [degLex.degree_lt_iff pos]
    intro c hc
    have h1 : R.coeff c ≠ 0 := fun z => mem_support_iff.mp hc (by rw [cP', zq c z])
    rw [hR, coeff_C_mul] at h1
    exact lt_of_cross_ne_zero hd (right_ne_zero_of_mul h1)
  · intro r k hk
    rw [cP'] at hk
    obtain ⟨h1, h2⟩ := dq r k hk
    refine ⟨h1, ?_⟩
    have hr : r.degree ≤ D := by
      by_contra! hr
      rw [zq r (limR r hr)] at hk
      simp at hk
    rw [Finsupp.degree_eq_sum, Fintype.sum_option] at h2
    omega
  · apply order_le_order
    intro n hn
    unfold value
    rw [aP']
    exact crossPrecision g m₀ Z hn

end Step

/-! ### The printed lists -/

section Lists
variable {S : Alphabet} {L : Labels}

open Slopes

/-- Slope smaller than zero is impossible for a nonconstant monomial: at `σ = 0` a slow symbol is
a vector of polynomials. -/
theorem no_slow (hS : PrimeSet S) (x : S) (B : L → RowRing S) (h : SlopeBelow x 0 B) :
    symbolClass B = 0 := by
  obtain ⟨D, clear, sec, cone⟩ := h
  have one : D = 1 := by
    ext1 b
    by_cases hb : b = 0
    · rw [hb, coeff_one, ite_eq_left rfl]
      exact (sectionPositive x sec).1
    · rw [coeff_one, ite_eq_right (Ne.symm hb)]
      by_contra ne
      have := cone b (mem_support_iff.mpr ne) hb
      rw [zero_mul] at this
      exact absurd (logSum_nonneg hS x b) (not_le.mpr this)
  funext l
  obtain ⟨N, hN⟩ := clear l
  rw [one, MvPolynomial.coe_one, one_mul] at hN
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (I4Base.Operators.mem_polynomialRows.mpr ⟨N, hN.symm⟩)

/-- A symbol with a finite slope is a class fixed by the `p`-power rotations, (F2). -/
theorem fixed_of_slope (hS : PrimeSet S) (x : S) (σ : ℝ) (B : L → RowRing S)
    (h : SlopeAtMost x σ B) : action hS B ∈ fixedMod x.val := by
  obtain ⟨D, clear, ⟨U, hU⟩, _⟩ := h
  choose N hN using clear
  have eD : 1 - X x * U = D := by rw [← hU, sub_sub_cancel]
  apply fixedOfDenominator hS x U (action_zero hS B)
  rw [eD, action_clear hS B D N hN]
  exact I4Contacto.toSeed (I4Contacto.expressionSpan hS x.val _)

theorem atMost_of_below {x : S} {σ : ℝ} {B : L → RowRing S} (h : SlopeBelow x σ B) :
    SlopeAtMost x σ B := by
  obtain ⟨D, clear, sec, cone⟩ := h
  exact ⟨D, clear, sec, fun b hb ne => (cone b hb ne).le⟩

variable {Y I : Type} [Fintype Y] [Fintype I]

/-- At positive slope the rotations of large level move every polynomial of positive fast
degree. -/
theorem positive_step (hS : PrimeSet S) (x : S) {σ : ℝ} (pos : 0 < σ) [Nonempty I]
    (By : Y → L → RowRing S) (Bx : I → L → RowRing S) (low : ∀ j, SlopeBelow x σ (By j))
    (le : ∀ i, SlopeAtMost x σ (Bx i))
    (top : ∀ c : I → K, c ≠ 0 → ¬ SlopeBelow x σ (fun l => ∑ i, c i • Bx i l)) :
    positiveStep x.val (fun j => action hS (By j)) (fun i => action hS (Bx i)) := by
  obtain ⟨D, N, sec, hN, cone⟩ := common_atMost hS x σ Bx le
  have fast := fastList hS x σ Bx D N sec hN top
  obtain ⟨u, pu, wu⟩ := extreme_exponent hS x σ Bx D N sec hN cone top
  obtain ⟨Ds, Q, slow, hQ⟩ := common_below hS x σ By low
  have slope : log (x.val : ℝ) < log (x.val : ℝ) + σ := by linarith
  obtain ⟨w, t, pw, pt, tr, wt, ct⟩ := I4Contacto.slowRay hS x Ds slope slow
  obtain ⟨V, hV⟩ := slow.1
  have eV : 1 - X x * V = Ds := by rw [← hV, sub_sub_cancel]
  obtain ⟨U, hU⟩ := sec
  have eU : 1 - X x * U = D := by rw [← hU, sub_sub_cancel]
  have gs := I4Contacto.sectionGrowth hS x w t pt wt pw V Q (fun j => action hS (By j))
    (fun j => action_zero hS (By j))
    (fun j => by rw [eV]; exact action_clear hS (By j) Ds (Q j) (hQ j)) (by rw [eV]; exact ct)
  have eqx (i : I) : applyOp S (1 - X x * U) (action hS (Bx i)) = expression S L (N i) := by
    rw [eU]
    exact action_clear hS (Bx i) D (N i) (hN i)
  have cone' : ∀ b ∈ (1 - X x * U).support, logWeight hS x (log (x.val : ℝ) + σ) b ≤ 0 := by
    rw [eU]
    exact cone
  have gf := I4Contacto.sectionGrowth hS x u _ (pt.trans tr) wu pu U N
    (fun i => action hS (Bx i)) (fun i => action_zero hS (Bx i)) eqx cone'
  exact sampleStep (I4Contacto.sampleFromUpper hS x u _ slope wu pu U N _
    (fun i => action_zero hS (Bx i)) eqx cone' (by rw [eU]; exact fast) _
    (I4Contacto.growthUpper hS x u wu pu tr gf gs))

omit [Fintype Y] in
/-- At slope zero the rotations of large level move every polynomial of positive fast degree. -/
theorem zero_moves (hS : PrimeSet S) (x : S) [IsEmpty Y] (y : Y → Series)
    (Bx : I → L → RowRing S) (le : ∀ i, SlopeAtMost x 0 (Bx i))
    (lx : LinearIndependent K (cl ∘ fun i => action hS (Bx i))) :
    Moves x.val y (fun i => action hS (Bx i)) := by
  have hp : x.val.Prime := hS _ x.property
  have xpos : (0 : ℝ) < x.val := by exact_mod_cast hp.pos
  obtain ⟨D, N, sec, hN, cone⟩ := common_atMost hS x 0 Bx le
  rw [add_zero] at cone
  have one : MvPolynomial.constantCoeff D = 1 := (sectionPositive x sec).1
  have eqx (i : I) := action_clear hS (Bx i) D (N i) (hN i)
  obtain ⟨C₀, C₀pos, excl⟩ := ZeroSlope.zeroSlope_rot hS (fun i => action hS (Bx i)) lx D one
    (fun i => by
      rw [eqx i]
      obtain ⟨_, M, A, r, _⟩ := expressionAllowed hS (N i)
      exact ⟨M, A, r⟩)
  obtain ⟨U, hU⟩ := sec
  have eU : 1 - X x * U = D := by rw [← hU, sub_sub_cancel]
  let u : Expn S := Finsupp.single x 1
  have ux : u x = 1 := Finsupp.single_eq_same
  have wu : logWeight hS x (log (x.val : ℝ)) u = 0 := by
    have h1 := logWeight_eq hS x 0 u
    rw [add_zero, zero_mul, sub_zero] at h1
    rw [h1]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : u j = 0 := Finsupp.single_eq_of_ne (mem_erase.mp hj).1
    rw [this, Nat.cast_zero, zero_mul]
  obtain ⟨c, grow⟩ := I4Contacto.sectionGrowth hS x u (log (x.val : ℝ))
    (log_pos (by exact_mod_cast hp.one_lt)) wu (by rw [ux]; exact Nat.one_pos) U N
    (fun i => action hS (Bx i)) (fun i => action_zero hS (Bx i))
    (fun i => by rw [eU]; exact eqx i) (by rw [eU]; exact cone)
  refine moves_of_level (c * (x.val * (C₀ + 1))) fun h => ?_
  obtain ⟨n, lo, hi⟩ := powerWindow hp.two_le (show 0 < C₀ * (h + 1) + 1 by omega)
  obtain ⟨g, prim⟩ := primitiveLevel hp n
  obtain ⟨s, E, hs, cl⟩ := grow n g (Subtype.ext (Units.ext (by
    change ((g.val ^ (x.val ^ n) : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one)))
  refine ⟨g, E, clearsRaise cl ?_, fun A a b => excl x.val n h g prim (by omega) A a b⟩
  rw [exp_log xpos] at hs
  have h1 : s ≤ c * x.val ^ n := by exact_mod_cast hs
  have h2 : C₀ * (h + 1) + 1 ≤ (C₀ + 1) * (h + 1) := by
    rw [add_mul]
    omega
  calc s ≤ c * x.val ^ n := h1
    _ ≤ c * (x.val * (C₀ * (h + 1) + 1)) := Nat.mul_le_mul_left _ hi
    _ ≤ c * (x.val * ((C₀ + 1) * (h + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = c * (x.val * (C₀ + 1)) * (h + 1) := by ring

open MonomialOrder in
/-- **Lemma 5.6 (`onestepfixed`).** `x` is the prime `p`; `By`, `Bx` are the symbols of the slow
list `y` and of the fast list `f_*`, with independent classes; `σ ≥ 0` is the largest slope: the
slow symbols have slope smaller than `σ`, the fast ones at most `σ`, and no nonzero combination of
the fast ones has slope smaller than `σ`. Being fixed by the `p`-power rotations is part of having
a slope (`fixed_of_slope`). For every `D` there is `C_D` such that every `P ∈ K[z, Y, X]` of
`z`-degree at most `h`, tuple degree at most `D` and positive degree in `X` has a nonzero `P'` with
strictly smaller leading `X`-monomial in graded lexicographic order, `z`-degree at most
`C_D (h + 1)`, tuple degree at most `2 D`, and `ord₀ P'(z, y, f_*) ≥ ord₀ P(z, y, f_*)`.
Uses: none. -/
theorem one_step [LinearOrder I] (hS : PrimeSet S) (x : S) {σ : ℝ} (hσ : 0 ≤ σ)
    (By : Y → L → RowRing S) (Bx : I → L → RowRing S) (low : ∀ j, SlopeBelow x σ (By j))
    (le : ∀ i, SlopeAtMost x σ (Bx i))
    (top : ∀ c : I → K, c ≠ 0 → ¬ SlopeBelow x σ (fun l => ∑ i, c i • Bx i l))
    (independent : LinearIndependent K fun i : Y ⊕ I => symbolClass (Sum.elim By Bx i)) (D : ℕ) :
    ∃ C_D : ℕ, ∀ (h : ℕ) (P : TwoLevel Y I), Bounded h D P → (∃ m ∈ P.support, m ≠ 0) →
      ∃ P' : TwoLevel Y I, P' ≠ 0 ∧
        degLex.toSyn (degLex.degree P') < degLex.toSyn (degLex.degree P) ∧
        Bounded (C_D * (h + 1)) (2 * D) P' ∧
        (value (fun j => action hS (By j)) (fun i => action hS (Bx i)) P).order ≤
          (value (fun j => action hS (By j)) (fun i => action hS (Bx i)) P').order := by
  have hp : x.val.Prime := hS _ x.property
  have reg : ∀ i l, RegularOperator S (Sum.elim By Bx i l) := by
    have gen : ∀ B : L → RowRing S, SlopeAtMost x σ B → ∀ l, RegularOperator S (B l) := by
      rintro B ⟨D, clear, sec, _⟩ l
      obtain ⟨N, hN⟩ := clear l
      exact ⟨N, D, (sectionPositive x sec).1, hN⟩
    rintro (j | i) l
    · exact gen _ (atMost_of_below (low j)) l
    · exact gen _ (le i) l
  have li := PrincipalNotation.classes_independent hS (Sum.elim By Bx) reg independent
  have ly : LinearIndependent K (cl ∘ fun j => action hS (By j)) :=
    li.comp (Sum.inl : Y → Y ⊕ I) Sum.inl_injective
  have lx : LinearIndependent K (cl ∘ fun i => action hS (Bx i)) :=
    li.comp (Sum.inr : I → Y ⊕ I) Sum.inr_injective
  have fy (j : Y) := fixed_of_slope hS x σ (By j) (atMost_of_below (low j))
  have fx (i : I) := fixed_of_slope hS x σ (Bx i) (le i)
  rcases isEmpty_or_nonempty I with emp | _
  · exact ⟨0, fun h P _ ⟨m, _, ne⟩ => absurd (Subsingleton.elim m 0) ne⟩
  rcases hσ.eq_or_lt with rfl | pos
  · have : IsEmpty Y := ⟨fun j => (independent.ne_zero (Sum.inl j)) (no_slow hS x (By j) (low j))⟩
    exact step_of_moves hp fy ly (zero_moves hS x _ Bx le lx) D
  · exact step_of_moves hp fy ly
      (moves_positive hp fy ly fx (positive_step hS x pos By Bx low le top)) D

end Lists

end

end CandidateI.Trace.OneStep
