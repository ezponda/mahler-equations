import CandidateI.Opening.Pascal

/-!
# The opening example of Article I: the values at a contracting place

Section 1, paragraph "The opening example".

* `opening_matrix`: the displayed matrix, with any two of its rows independent.
* `values_at_place`: any two of `G(β), G(β²), G(β³)` are algebraically independent at every contracting place, and the equation
  generates every relation.
* `opening_two_adic`, `two_adic_place`: the `2`-adic completion, at `2/3` and at `2`.

The complex embedding is `Principal.abstract_statement`. No external input.
-/

set_option autoImplicit false

open ArticleI MvPolynomial I4Contacto
open I4Descenso (Place evaluationField)

noncomputable section
namespace CandidateI.Opening

section Field
variable {F : Type} [NormedField F] [CompleteSpace F] {φ : K →+* F}

omit [CompleteSpace F] in
/-- Independent classes give algebraically independent values, from the statement on rank and ideal. -/
theorem independent_of_classes {ι : Type} [Fintype ι] {f : ι → Series} {β : K} {y : ι → F}
    (h : I4Descenso.Specialization.RankAndIdeal φ f β y) (li : LinearIndependent K (cl ∘ f)) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K y := by
  intro _
  have bot : Ideal.span (generators f β) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, k, ⟨N, D, rep, d, e⟩, rfl⟩
    have zero : ∑ i, c i • (cl ∘ f) i = 0 := by
      have : cl (∑ i, c i • f i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr ⟨N, D, rep⟩
      simpa only [map_sum, map_smul, Function.comp_apply] using this
    have c0 := Fintype.linearIndependent_iff.mp li c zero
    have N0 : N = 0 := by
      have r := rep.2
      simp only [c0, zero_smul, Finset.sum_const_zero, mul_zero] at r
      exact Polynomial.coe_injective K (r.symm.trans Polynomial.coe_zero.symm)
    have k0 : k = 0 := by
      rw [N0, Polynomial.eval_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_right d
    simp [affine, c0, k0]
  exact algebraicIndependent_iff_ker_eq_bot.mpr (h.2.trans bot)

omit [CompleteSpace F] in
/-- The value of `V_d f` at `z` is the value of `f` at `z^d`. -/
theorem absolute_V {d : ℕ} (hd : 0 < d) {f : Series} {z y : F} :
    Absolute φ z (V d f) y ↔ Absolute φ (z ^ d) f y := by
  have inj : Function.Injective (fun i : ℕ => d * i) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  have zero : ∀ i ∉ Set.range (fun j => d * j), placeTerm φ z (V d f) i = 0 := by
    intro i hi
    have nd : ¬ d ∣ i := fun ⟨j, h⟩ => hi ⟨j, h.symm⟩
    simp [placeTerm, V, nd]
  have eq : placeTerm φ z (V d f) ∘ (fun j => d * j) = placeTerm φ (z ^ d) f := by
    funext j
    simp [placeTerm, V, Nat.mul_div_cancel_left _ hd, pow_mul]
  rw [Absolute, Absolute, ← eq]
  refine and_congr (inj.hasSum_iff zero).symm ?_
  exact (inj.summable_iff (f := fun n => ‖placeTerm φ z (V d f) n‖) fun i hi => by
    rw [zero i hi, norm_zero]).symm

omit [CompleteSpace F] in
/-- `G(β) = β + G(β²) + G(β³)` at any embedding, for absolutely convergent sums. -/
theorem value_relation {G : Series} (hG : Pascal G) {z a b c : F} (h0 : Absolute φ z G a)
    (h1 : Absolute φ (z ^ 2) G b) (h2 : Absolute φ (z ^ 3) G c) : a = z + b + c := by
  have hX : Absolute φ z PowerSeries.X z := Absolute.single 1 (by simp [placeTerm])
    fun j ne => by simp [placeTerm, PowerSeries.coeff_X, ne]
  have h := (hX.add ((absolute_V two_pos).mpr h1)).add ((absolute_V three_pos).mpr h2)
  have e : G = PowerSeries.X + V 2 G + V 3 G := by
    rw [← hG.2]
    ring
  rw [← e] at h
  exact h0.1.unique h.1

/-- The matrix of the opening example. -/
def openingMatrix : Matrix (Fin 3) (Fin 2) K := !![1, 0; 0, 1; 1, -1]

omit [CompleteSpace F] in
/-- **Article I, Section 1, "The opening example"**, the display: `(G(α), G(α²), G(α³))` is
`(0, 0, -α) + M (G(α), G(α²))` with `M = (1 0; 0 1; 1 -1)`, and every two rows of `M` are independent.
Uses: none. Difference: stated for every embedding `φ` of `K` in a normed field where the three sums converge absolutely;
the complex case of the paper is `φ = embed`. -/
theorem opening_matrix {G : Series} (hG : Pascal G) {α : K} {y : Fin 3 → F}
    (h0 : Absolute φ (φ α) G (y 0)) (h1 : Absolute φ (φ α ^ 2) G (y 1))
    (h2 : Absolute φ (φ α ^ 3) G (y 2)) :
    (∀ i, y i = φ (![0, 0, -α] i) + ∑ j, φ (openingMatrix i j) * ![y 0, y 1] j) ∧
    ∀ i j : Fin 3, i ≠ j → LinearIndependent K ![openingMatrix i, openingMatrix j] := by
  constructor
  · have r := value_relation hG h0 h1 h2
    intro i
    fin_cases i
    · simp [openingMatrix]
    · simp [openingMatrix]
    · simp [openingMatrix]
      linear_combination -r
  · intro i j ne
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have a := congrFun h 0
    have b := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp [openingMatrix] at ne a b <;> constructor <;>
      first
      | linear_combination a
      | linear_combination b
      | linear_combination a - b
      | linear_combination a + b

omit [CompleteSpace F] in
/-- The kernel of the evaluation at `(y₀, y₁, y₂)` with `y₀ = β + y₁ + y₂` and `y₁, y₂` independent. -/
theorem ker_generated [Algebra K F] {y : Fin 3 → F} {β : K}
    (rel : y 0 = algebraMap K F β + y 1 + y 2) (ind : AlgebraicIndependent K ![y 1, y 2]) :
    RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] F).toRingHom =
      Ideal.span {X 0 - X 1 - X 2 - C β} := by
  refine I4Descenso.Specialization.kernelViaSublist _ y ![1, 2] ?_ ?_ ?_
  · convert ind using 1
    funext i
    fin_cases i <;> rfl
  · rw [Ideal.span_le]
    rintro _ rfl
    change aeval y (X 0 - X 1 - X 2 - C β) = 0
    simp only [map_sub, aeval_X, aeval_C, rel]
    ring
  · intro i
    fin_cases i
    · refine ⟨X 0 + X 1 + C β, Ideal.subset_span ?_⟩
      simp
      ring
    · exact ⟨X 0, by simp⟩
    · exact ⟨X 1, by simp⟩

end Field

/-- **Article I, Section 1, "The opening example"**, at a contracting place. For `β ≠ 0` algebraic and a place `v` of a
number field with an embedding `φ` such that `|φ(β)| < 1`: `G` converges absolutely at `β, β², β³`, any two of the three
values are algebraically independent over `K`, and the equation generates every relation among the three.
Uses: none (Theorem A(1) at a contracting place). Difference: the place may belong to any number field. The given complex
embedding is `Principal.abstract_statement`. -/
theorem values_at_place {G : Series} (hG : Pascal G) {β : K} (nz : β ≠ 0) {E : Type} [Field E]
    [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ β‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : Fin 3 → evaluationField v,
      Absolute φ (φ β) G (y 0) ∧ Absolute φ (φ β ^ 2) G (y 1) ∧ Absolute φ (φ β ^ 3) G (y 2) ∧
      AlgebraicIndependent K ![y 0, y 1] ∧ AlgebraicIndependent K ![y 0, y 2] ∧
      AlgebraicIndependent K ![y 1, y 2] ∧
      RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {X 0 - X 1 - X 2 - C β} := by
  intro _
  let val (f : Series) : evaluationField v := ∑' n, placeTerm φ (φ β) f n
  have dim (P : Fin 2 → MvPolynomial pair K) : Module.finrank ℚ (Width.diffSpace P) ≤ 2 := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    decide
  have pairOf (f g : Series) (sf : SolutionOn pair f) (sg : SolutionOn pair g)
      (li : LinearIndependent K ![cl f, cl g]) :
      Absolute φ (φ β) f (val f) ∧ Absolute φ (φ β) g (val g) ∧
        AlgebraicIndependent K ![val f, val g] := by
    have sol (i : Fin 2) : SolutionOn pair (![f, g] i) := by fin_cases i <;> assumption
    choose P hP hr using fun i => (sol i).2.2
    have h := Places.atPlaceValues primePair P hP (fun i => (sol i).2.1) hr (dim P) v φ nz lt
    have li' : LinearIndependent K (cl ∘ ![f, g]) := by
      convert li using 1
      funext i
      fin_cases i <;> rfl
    have ai := independent_of_classes h.2.1.1 li'
    refine ⟨h.1 0, h.1 1, ?_⟩
    convert ai using 1
    funext i
    fin_cases i <;> rfl
  have s1 : SolutionOn pair G := by simpa [Vone] using pascalSolution hG one_pos
  have s2 : SolutionOn pair (V 2 G) := pascalSolution hG two_pos
  have s3 : SolutionOn pair (V 3 G) := pascalSolution hG three_pos
  have r := classes_rank hG
  have p := pairOf G (V 2 G) s1 s2 r.2.2.1.1
  have q := pairOf G (V 3 G) s1 s3 r.2.2.2.1.1
  have t := pairOf (V 2 G) (V 3 G) s2 s3 r.2.2.2.2.1
  have h1 := (absolute_V two_pos).mp p.2.1
  have h2 := (absolute_V three_pos).mp q.2.1
  exact ⟨![val G, val (V 2 G), val (V 3 G)], p.1, h1, h2, p.2.2, q.2.2, t.2.2,
    ker_generated (value_relation hG p.1 h1 h2) t.2.2⟩

/-- At a place where `|2| < 1` also `|2/3| < 1`. -/
theorem two_thirds_contracting {E : Type} [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (two : ‖φ 2‖ < 1) : ‖φ (2 / 3)‖ < 1 := by
  cases v with
  | inl w =>
    rw [map_ofNat] at two
    have h : ‖(2 : ℂ)‖ < 1 := two
    norm_num at h
  | inr w =>
    have ultra := finiteEvaluationUltra w (φ 3) (-φ 2)
    rw [← map_neg, ← map_add, show (3 + -2 : K) = 1 by norm_num, map_one, norm_one, map_neg, norm_neg]
      at ultra
    have three : 1 ≤ ‖φ 3‖ := (le_max_iff.mp ultra).resolve_right (not_le.mpr two)
    rw [map_div₀, norm_div]
    exact (div_le_self (norm_nonneg _) three).trans_lt two

/-- **Article I, Section 1, "The opening example"**, last sentence: the same conclusion in the `2`-adic completion at `2/3` and at
`2`. The place is given by `|2| < 1`; it exists (`two_adic_place`). The number `2` lies outside the complex disc.
Uses: none. Difference: proved from Theorem A(1) at a contracting place, where the text quotes Theorem 8.1. -/
theorem opening_two_adic {G : Series} (zero : PowerSeries.constantCoeff G = 0)
    (eq : G - V 2 G - V 3 G = PowerSeries.X) {E : Type} [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (two : ‖φ 2‖ < 1) (β : K) (hβ : β = 2 / 3 ∨ β = 2) :
    let _ := φ.toAlgebra
    ∃ y : Fin 3 → evaluationField v,
      Absolute φ (φ β) G (y 0) ∧ Absolute φ (φ β ^ 2) G (y 1) ∧ Absolute φ (φ β ^ 3) G (y 2) ∧
      AlgebraicIndependent K ![y 0, y 1] ∧ AlgebraicIndependent K ![y 0, y 2] ∧
      AlgebraicIndependent K ![y 1, y 2] ∧
      RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {X 0 - X 1 - X 2 - C β} := by
  rcases hβ with rfl | rfl
  · exact values_at_place ⟨zero, eq⟩ (by norm_num) v φ (two_thirds_contracting v φ two)
  · exact values_at_place ⟨zero, eq⟩ two_ne_zero v φ two

/-- A `2`-adic place of `ℚ` with an embedding of `K`, as used in `opening_two_adic`. -/
theorem two_adic_place : ∃ (v : NumberField.FinitePlace ℚ) (φ : K →+* evaluationField (.inr v)),
    ‖φ 2‖ < 1 := by
  obtain ⟨v, φ, h, -⟩ := CandidateI.SparsePlace.Control.exists_contracting
  exact ⟨v, φ, h⟩

end CandidateI.Opening
end
