import CandidateII.Bridge.Corollaries
import Core.Total226

/-!
# The equations of the Main Theorem in the setting of Section 6 (Article II)

Section 6 treats `F = g + ∑_{d ∈ 𝒜} a_d(z) F(z^{qd})` and assumes *deep independence*: at every point `x` the
family `(θ^j F)(x^{q^i n})`, `n ≥ 1`, `(n,q) = 1`, `j ≥ 0`, is algebraically independent for all large `i`. The
setting is `II222.System K q` (`Core/Deep222.lean`). The article says that deep independence holds for the
equations of the Main Theorem under (R1)-(R3), since the pivot condition (1.3) holds at `x^{q^i}` for all large
`i`. This file proves it:

* `formal_equation`: the scalar equation of `F^{[0,0]}` at a node, with the letters as elements of `Lab q`;
* `deep_independence`: deep independence for all derivative orders in the argument, at every point;
* `mainSystem`: the resulting `System`, to which the results of Section 6 apply;
* `independent_of_no_pair`, `dependent_of_pair`: Corollary 6.4 for these equations.

Uses: OpenAI library (through Theorem A.1).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 Filter PowerSeries

/-- The letters of the equation (1.2) as labels prime to `q`. -/
def letters {ℓ q : ℕ} {I : Type} {G : I → Type} (t : Data ℓ q I G) (c : I) : Finset (Lab q) :=
  (alphabet t c).subtype (fun n => 0 < n ∧ n.Coprime q)

section Equation
variable {K : Type} [Field K] [CharZero K] {q ℓ : ℕ} [hp : Fact ℓ.Prime] {I : Type} {G : I → Type}
  (t : Data ℓ q I G) (c : I) (x : K × K) (g : G c)

theorem letter_prop (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (d : ℕ) (hd : d ∈ alphabet t c) :
    0 < d ∧ d.Coprime q :=
  ⟨Nat.pos_of_ne_zero (by
    rintro rfl
    have := II107.letter t c hq 0 hd
    omega), II107.dcoprime t c d hd hqℓ⟩

omit hp in
theorem mem_letters (d : Lab q) : d ∈ letters t c ↔ d.val ∈ alphabet t c := by
  simp [letters]

theorem hassePair_branch (d : ℕ) :
    hassePair 0 0 (branch t c x d) = (weight t c x d).toPowerSeries := by
  by_cases h : d = 1
  · simp [branch, h, hassePair, coeff_zero_eq_constantCoeff]
  by_cases e : d = ℓ <;> simp [branch, h, e, hp.out.ne_one, hassePair, coeff_zero_eq_constantCoeff]

/-- The equation of the series `F^{[0,0]} = F_{c,g;v,w}` in `z`. -/
theorem formal_equation (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) {F : Germ K} (sol : solves t c x g F) :
    hassePair 0 0 F = II107.input t K c g + ∑ d ∈ letters t c,
      series (by omega : 0 < q) (letters t c) (fun d => weight t c x d.val) (hassePair 0 0 F) d := by
  have E := congrArg (hassePair 0 0) ((II107.fixed t c x g F).mp sol).2
  have add (A B : Germ K) : hassePair 0 0 (A + B) = hassePair 0 0 A + hassePair 0 0 B := by
    simp [hassePair]
  have mul (A B : Germ K) : hassePair 0 0 (A * B) = hassePair 0 0 A * hassePair 0 0 B := by
    simp [hassePair, coeff_zero_eq_constantCoeff]
  have sum (s : Finset ℕ) (f : ℕ → Germ K) :
      hassePair 0 0 (∑ d ∈ s, f d) = ∑ d ∈ s, hassePair 0 0 (f d) := by
    simp only [hassePair, map_sum]
  have source : hassePair 0 0 (liftZ (II107.input t K c g)) = II107.input t K c g := by
    simp [hassePair, liftZ]
  rw [II107.op, add, sum, source] at E
  refine E.trans (congrArg _ ?_)
  let term (d : ℕ) : PowerSeries K := (weight t c x d).toPowerSeries *
    (if h : q * d ≠ 0 then expand (q * d) h (hassePair 0 0 F) else 0)
  have e1 : ∀ d ∈ alphabet t c,
      hassePair 0 0 (branch t c x d * II106.subst (q * d) F) = term d := by
    intro d hd
    have hd0 : q * d ≠ 0 := (Nat.mul_pos (by omega) (letter_prop t c hq hqℓ d hd).1).ne'
    simp only [term]
    rw [mul, hassePair_branch, II106.subst, dite_eq_left hd0, dite_eq_left hd0, hasse_expandParameters]
  rw [Finset.sum_congr rfl e1, letters,
    ← Finset.sum_subtype_of_mem (p := fun n : ℕ => 0 < n ∧ n.Coprime q) term
      (fun d hd => letter_prop t c hq hqℓ d hd)]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hd0 : q * d.val ≠ 0 := (Nat.mul_pos (by omega) d.property.1).ne'
  simp only [term, series]
  rw [dite_eq_left hd0]

theorem input_mul (c : I) (g : G c) :
    II107.input t K c g * ((1 - Polynomial.X ^ t.a c g : Polynomial K) ^ t.b c g).toPowerSeries =
      (liftP K (t.p c g)).toPowerSeries := by
  have dc := II107.denom (K := K) t c g
  have ec : liftP K ((1 - Polynomial.X ^ t.a c g) ^ t.b c g) =
      (1 - Polynomial.X ^ t.a c g : Polynomial K) ^ t.b c g := by simp [liftP]
  rw [ec] at dc
  rw [II107.input, ec, mul_comm, ← mul_assoc,
    PowerSeries.mul_inv_cancel _ (by rw [dc]; exact one_ne_zero), one_mul]

omit [CharZero K] hp in
theorem denominator_ne_zero [Algebra K ℂ] (c : I) (g : G c) (y : K) (hy : ‖algebraMap K ℂ y‖ < 1) :
    ((1 - Polynomial.X ^ t.a c g : Polynomial K) ^ t.b c g).eval y ≠ 0 := by
  have ha := ((t.ok c).2.2.2.2 g).2.2.1
  have ne : y ^ t.a c g ≠ 1 := by
    intro he
    have lt := pow_lt_one₀ (norm_nonneg _) hy ha.ne'
    rw [← norm_pow, ← map_pow, he, map_one, norm_one] at lt
    exact lt.false
  simpa using pow_ne_zero (t.b c g) (sub_ne_zero.mpr (Ne.symm ne))

end Equation

section Deep
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
  {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

/-- **Deep independence for the equations of the Main Theorem** under (R1)-(R3) (Article II, Section 6, third
paragraph), at any point `α` and for all derivatives in the argument. Uses: OpenAI library. -/
theorem deep_independence (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) {F : Germ K} (sol : solves t c x g F)
    (α : K) (hα : disk α) :
    ∀ᶠ h : ℕ in atTop, AlgebraicIndependent K
      (fun z : Obs q => jets (hassePair 0 0 F) (α ^ (q ^ h * z.1.val)) z.2) := by
  let N : I → Set (K × K) := fun _ => {x}
  have ex : ∀ (b : Block N) (g' : G b.1), ∃ F' : Germ K, solves t b.1 b.2.val g' F' :=
    fun b g' => (II107.unique t b.1 b.2.val g' hq).exists
  choose F' hF' using ex
  let b0 : Block N := ⟨c, ⟨x, rfl⟩⟩
  have same : F' b0 g = F := (II107.unique t c x g hq).unique (hF' b0 g) sol
  let z0 : Fin 1 → Index q G N := fun _ => ⟨⟨b0, g, 1, 0, 0, 0⟩, one_pos, Nat.coprime_one_left _⟩
  have H := II183.terminalInfinite204 (C := AlgebraicClosure (ZMod ℓ)) t N j α hq hqℓ residual hα.1 hα.2
    (by rintro i y (rfl : y = x); exact permitted) F' hF' 1 z0
  filter_upwards [H] with h hh
  let e : Obs q → {u : Index q G N // ∃ i, u.val.1 = (z0 i).val.1} := fun z =>
    ⟨⟨⟨b0, g, z.1.val, z.2, 0, 0⟩, z.1.property⟩, ⟨0, rfl⟩⟩
  have he : Function.Injective e := by
    intro z z' hz
    have h1 := congrArg (fun u => u.val.val.2.2.1) hz
    have h2 := congrArg (fun u => u.val.val.2.2.2.1) hz
    exact Prod.ext (Subtype.ext h1) h2
  convert hh.comp e he using 1
  funext z
  simp only [Function.comp_def, II181.valAt, e, same, jets, ev, II107.term, map_pow, ← pow_mul]

/-- The equation (1.2) at a permitted node, under (R1)-(R3), as a system of Section 6. The series is
`F_{c,g;v,w}` and the weight of the letter `d` is `a_d = weight t c (v,w) d`. -/
def mainSystem (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) (F : Germ K) (sol : solves t c x g F) :
    System K q where
  hq := hq
  S := letters t c
  A d := weight t c x d.val
  P := (liftP K (t.p c g), (1 - Polynomial.X ^ t.a c g) ^ t.b c g)
  f := hassePair 0 0 F
  b := II107.input t K c g
  eq := formal_equation t c x g hq hqℓ sol
  rat := input_mul t c g
  reg := denominator_ne_zero t c g
  deep := deep_independence hq hqℓ t residual j c x permitted g sol

/-- The letters `1` and `ℓ` as labels. -/
def letterOne (q : ℕ) : Lab q := ⟨1, one_pos, Nat.coprime_one_left _⟩

/-- See `letterOne`. -/
def letterLong (hqℓ : Nat.Coprime q ℓ) : Lab q := ⟨ℓ, (Fact.out : ℓ.Prime).pos, hqℓ.symm⟩

/-- **Corollary 6.4, sufficiency, for the equations of the Main Theorem**, with extra letters allowed.
`A = a_1` and `B = a_ℓ`. If there is no pair `A(β) = B(β^{ℓ^k}) = 0` with `β` a point and `k ≥ 0`, then the family
of all labelled argument derivatives is independent at every point. Uses: OpenAI library. -/
theorem independent_of_no_pair (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) {F : Germ K} (sol : solves t c x g F)
    (none : ∀ β : K, disk β → ∀ k : ℕ, (weight t c x 1).eval β = 0 →
      (weight t c x ℓ).eval (β ^ (ℓ ^ k)) ≠ 0)
    (α : K) (hα : disk α) :
    AlgebraicIndependent K (fun z : Obs q => jets (hassePair 0 0 F) (α ^ z.1.val) z.2) := by
  refine II222.sufficient (mainSystem hq hqℓ t residual j c x permitted g F sol) (letterOne q)
    (letterLong hqℓ) rfl (Fact.out : ℓ.Prime) ?_ ?_ ?_ none α hα
  · exact (mem_letters t c _).mpr (by simp [letterOne, alphabet])
  · exact (mem_letters t c _).mpr (by simp [letterLong, alphabet])
  · intro d hd h1 h2 hdiv
    have hd' : d.val ∈ alphabet t c := (mem_letters t c d).mp hd
    simp only [alphabet, Finset.mem_insert] at hd'
    rcases hd' with h | h | h
    · exact h1 (Subtype.ext h)
    · exact h2 (Subtype.ext h)
    · have hc := ((t.ok c).2.2.2.1 d.val h).2.1
      have hc' : Nat.Coprime d.val ℓ := (Nat.coprime_mul_iff_right.mp hc).2
      exact (Fact.out : ℓ.Prime).ne_one (Nat.dvd_one.mp (hc' ▸ Nat.dvd_gcd hdiv dvd_rfl))

/-- **Corollary 6.4, necessity, for the equations of the Main Theorem** without extra letters: a pair
`A(β) = B(β^{ℓ^k}) = 0` gives a dependence at the point `β` itself. Uses: OpenAI library. -/
theorem dependent_of_pair (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) {F : Germ K} (sol : solves t c x g F)
    (more : t.more c = ∅) (β : K) (hβ : disk β) (k : ℕ) (h1 : (weight t c x 1).eval β = 0)
    (h2 : (weight t c x ℓ).eval (β ^ (ℓ ^ k)) = 0) :
    ¬ AlgebraicIndependent K (fun z : Obs q => jets (hassePair 0 0 F) (β ^ z.1.val) z.2) := by
  refine II222.necessary (mainSystem hq hqℓ t residual j c x permitted g F sol) (letterOne q)
    (letterLong hqℓ) rfl (Fact.out : ℓ.Prime) ?_ β hβ k h1 h2
  ext d
  change d ∈ letters t c ↔ _
  rw [mem_letters, alphabet, more]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.insert_empty, Subtype.ext_iff, letterOne,
    letterLong]

end Deep

end CandidateII.Zeros
