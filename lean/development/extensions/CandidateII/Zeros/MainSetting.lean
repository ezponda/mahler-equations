import CandidateII.Zeros.Setting

/-!
# The equations of the Main Theorem in the setting of Section 6, zero weights discarded (Article II)

Section 6 asks that the weights of the least and of the greatest letter be nonzero. The data of the Main Theorem may contain extra
letters `d ∈ I_c` with `P_{c,d} = 0`. As in the article, the letters whose weight is zero are discarded first. Under (R1)-(R3) and at a
permitted node the weights of `1` and `ℓ` are nonzero, so every equation of the Main Theorem is then an equation of Section 6, with
deep independence for all orders and no further hypothesis.

* `weight_one_ne_zero`, `weight_long_ne_zero`: from (R1) and the condition on the node.
* `activeLetters`: the letters with nonzero weight; `ofMainActive`: the equation of Section 6.
* `main_in_setting`: the resulting equation of Section 6 satisfies deep independence for all orders.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II230 Filter
open scoped Classical

section Weights
variable {K : Type} [Field K] [CharZero K] {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

theorem weights_ne_zero (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K) (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (d : ℕ)
    (hd : d = 1 ∨ d = ℓ) : weight t c x d ≠ 0 :=
  II108.activeOfTests (C := AlgebraicClosure (ZMod ℓ)) (N := fun _ : I => ({x} : Set (K × K))) t j residual
    (by rintro i y (rfl : y = x); exact permitted) ⟨c, ⟨x, rfl⟩⟩ d hd

/-- `a_1 = A_c + w D_c ≠ 0` under (R1) at a permitted node. -/
theorem weight_one_ne_zero (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K) (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) :
    weight t c x 1 ≠ 0 := weights_ne_zero t residual j c x permitted 1 (Or.inl rfl)

/-- `a_ℓ = v B_c ≠ 0` under (R1) at a permitted node. -/
theorem weight_long_ne_zero (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K) (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) :
    weight t c x ℓ ≠ 0 := weights_ne_zero t residual j c x permitted ℓ (Or.inr rfl)

/-- The letters of the equation (1.2) whose weight at the node `x = (v,w)` is not zero. -/
def activeLetters (t : Data ℓ q I G) (c : I) (x : K × K) : Finset ℕ :=
  (alphabet t c).filter (fun d => weight t c x d ≠ 0)

omit [Fact ℓ.Prime] in
theorem mem_activeLetters (t : Data ℓ q I G) (c : I) (x : K × K) (d : ℕ) :
    d ∈ activeLetters t c x ↔ d ∈ alphabet t c ∧ weight t c x d ≠ 0 := Finset.mem_filter

/-- The greatest letter with nonzero weight. -/
def topLetter (t : Data ℓ q I G) (c : I) (x : K × K) : ℕ := (activeLetters t c x).sup id

omit [Fact ℓ.Prime] in
theorem topLetter_mem (t : Data ℓ q I G) (c : I) (x : K × K) (one : weight t c x 1 ≠ 0) :
    topLetter t c x ∈ activeLetters t c x := by
  have ne : (activeLetters t c x).Nonempty :=
    ⟨1, (mem_activeLetters t c x 1).mpr ⟨by simp [alphabet], one⟩⟩
  obtain ⟨d, hd, e⟩ := Finset.exists_mem_eq_sup _ ne id
  rw [topLetter, e]
  exact hd

/-- The letters with nonzero weight, as an alphabet of Section 6 with least letter `1`. -/
def activeAlphabet (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G) (c : I) (x : K × K)
    (one : weight t c x 1 ≠ 0) : Alphabet K q 1 (topLetter t c x) where
  S := activeLetters t c x
  A d := weight t c x d
  pq := by omega
  pm := one_pos
  lo := (mem_activeLetters t c x 1).mpr ⟨by simp [alphabet], one⟩
  hi := topLetter_mem t c x one
  bounds d hd := ⟨(letter_prop t c hq hqℓ d ((mem_activeLetters t c x d).mp hd).1).1, Finset.le_sup (f := id) hd⟩
  cop d hd := (letter_prop t c hq hqℓ d ((mem_activeLetters t c x d).mp hd).1).2

variable [Algebra K ℂ]

/-- **The equation (1.2) at a node as an equation of Section 6**, with the zero weights discarded. The hypotheses on the
weights of `1` and `ℓ` hold under (R1) at a permitted node (`weight_one_ne_zero`, `weight_long_ne_zero`). -/
def ofMainActive (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G) (c : I) (x : K × K) (g : G c)
    (F : Germ K) (sol : solves t c x g F) (one : weight t c x 1 ≠ 0) (long : weight t c x ℓ ≠ 0) :
    Equation K q 1 (topLetter t c x) where
  a := activeAlphabet hq hqℓ t c x one
  two_le := hq
  lt := lt_of_lt_of_le (Fact.out : ℓ.Prime).one_lt
    (Finset.le_sup (f := id) ((mem_activeLetters t c x ℓ).mpr ⟨by simp [alphabet], long⟩))
  lo_ne := one
  hi_ne := ((mem_activeLetters t c x _).mp (topLetter_mem t c x one)).2
  P := (liftP K (t.p c g), (1 - Polynomial.X ^ t.a c g) ^ t.b c g)
  f := hassePair 0 0 F
  b := II107.input t K c g
  eq := by
    refine (formal_equation t c x g hq hqℓ sol).trans (congrArg _ ?_)
    let T : ℕ → PowerSeries K := fun d => (weight t c x d).toPowerSeries * II230.sub (q * d) (hassePair 0 0 F)
    have drop : ∑ d ∈ activeLetters t c x, T d = ∑ d ∈ alphabet t c, T d :=
      Finset.sum_filter_of_ne (fun d _ h h0 => h (by simp only [T]; rw [h0, Polynomial.coe_zero, zero_mul]))
    refine Eq.trans ?_ drop.symm
    simp only [T]
    rw [letters, ← Finset.sum_subtype_of_mem (p := fun n : ℕ => 0 < n ∧ n.Coprime q)
      (fun d => (weight t c x d).toPowerSeries * II230.sub (q * d) (hassePair 0 0 F))
      (fun d hd => letter_prop t c hq hqℓ d hd)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hd : q * d.val ≠ 0 := (Nat.mul_pos (by omega) d.property.1).ne'
    simp only [series, II230.sub, dite_eq_left hd]
  rat := input_mul t c g
  reg := denominator_ne_zero t c g

/-- **Every equation of the Main Theorem is an equation of Section 6 with deep independence for all orders** (third paragraph of
Section 6): under (R1)-(R3) and at a permitted node, after the zero weights are discarded. The series is `F_{c,g;v,w}` and the
weights are those of (1.2).

Uses: OpenAI library (through Theorem A.1). -/
theorem main_in_setting [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) (F : Germ K) (sol : solves t c x g F) :
    ∃ e : Equation K q 1 (topLetter t c x), e.f = hassePair 0 0 F ∧ (∀ d, e.a.A d = weight t c x d) ∧
      (∀ d, d ∈ e.a.S ↔ d ∈ alphabet t c ∧ weight t c x d ≠ 0) ∧ DeepJets e :=
  ⟨ofMainActive hq hqℓ t c x g F sol (weight_one_ne_zero t residual j c x permitted)
    (weight_long_ne_zero t residual j c x permitted), rfl, fun _ => rfl, mem_activeLetters t c x,
    fun α hα => deep_independence hq hqℓ t residual j c x permitted g sol α hα⟩

end Weights

end CandidateII.Zeros
