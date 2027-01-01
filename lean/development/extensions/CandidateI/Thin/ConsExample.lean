import CandidateI.Thin.ConsIdent
import CandidateI.Thin.ConsMain

/-!
# The example with bases 6, 10, 15 (Article I, introduction and `thin.tex`, "Three bases")

`F(0) = 0`, `F(z) = z/(1 − z) + F(z^6) + F(z^{10}) + F(z^{15})`. With `p = 2` the bases prime to
`2` are powers of `c = 15`, so the trace at `2` is finite (Corollary `steps`, `trace_inverse`), and
Corollary `firstpowers` (case of Theorem `thin`, `firstpowers_thin_case`) with `D = 15` gives:
the values `F(α^n)`, `1 ≤ n ≤ 100`, have transcendence degree `100 − ⌊100/15⌋ = 94` at every place
`v` of every number field with `|α|_v < 1`, `α ≠ 0`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open BetaI MvPolynomial CandidateI.Powers
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

/-- The seed `z/(1 − z)`: character of conductor one, weight zero. -/
def labelOne : Label := ⟨1, one_pos, 1, DirichletCharacter.isPrimitive_one_level_one, 0⟩

theorem basisSeed_one :
    basisSeed (some labelOne) = PowerSeries.mk fun n => if n = 0 then (0 : K) else 1 := by
  ext n
  simp only [basisSeed, seed, seedSequence, PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · have h1 : labelOne.χ (n : ZMod labelOne.level) = 1 := by
      have : labelOne.χ = 1 := DirichletCharacter.level_one _
      rw [this]
      exact MulChar.one_apply
        (@isUnit_of_subsingleton _ _ (inferInstanceAs (Subsingleton (ZMod 1))) _)
    have h2 : labelOne.weight = 0 := rfl
    rw [labelValue, h1, h2, pow_zero, one_mul]

/-- The primes up to `M`. -/
def SN (M : ℕ) : Alphabet := (Finset.range (M + 1)).filter Nat.Prime

theorem SN_prime (M : ℕ) : PrimeSet (SN M) := fun _ hp => (Finset.mem_filter.mp hp).2

theorem SN_sub (M : ℕ) : ∀ n ∈ Icc 1 M, n.primeFactors ⊆ SN M := by
  intro n hn q hq
  have hn' := Finset.mem_Icc.mp hn
  have hqn : q ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq⟩

/-- **The example** (`thin.tex`): transcendence degree `N − ⌊N/15⌋` for `F(α^n)`, `1 ≤ n ≤ N`. -/
theorem example_6_10_15_N (F : Series) (hF0 : PowerSeries.constantCoeff F = 0)
    (hF : F = (PowerSeries.mk fun n => if n = 0 then (0 : K) else 1) + V 6 F + V 10 F + V 15 F)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) (N : ℕ) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 N) => powVal φ α F n.val) =
      ((N - N / 15 : ℕ) : Cardinal) := by
  set M : ℕ := max N 15 with hMdef
  have hM : 15 ≤ M := le_max_right _ _
  have hNM : N ≤ M := le_max_left _ _
  have hs := SN_prime M
  have S100_sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ SN M := fun n hn =>
    SN_sub M n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hNM⟩)
  obtain ⟨u, hu⟩ := exists_labels hs (SN_sub M)
  have hu6 : index (SN M) (u 6) = 6 := hu 6 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
  have hu10 : index (SN M) (u 10) = 10 := hu 10 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
  have hu15 : index (SN M) (u 15) = 15 := hu 15 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
  have hne : ∀ x y : SN M →₀ ℕ, index (SN M) x ≠ index (SN M) y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have hidx0 : index (SN M) (0 : SN M →₀ ℕ) = 1 := by simp [index]
  have h6_15 : u 6 ≠ u 15 := hne _ _ (by rw [hu6, hu15]; decide)
  have h10_15 : u 10 ≠ u 15 := hne _ _ (by rw [hu10, hu15]; decide)
  have h0_15 : (0 : SN M →₀ ℕ) ≠ u 15 := hne _ _ (by rw [hidx0, hu15]; decide)
  set e : Fin 3 → SN M →₀ ℕ := ![u 6, u 10, u 15] with he
  have hidx : ∀ k, index (SN M) (e k) = ![6, 10, 15] k := by
    intro k
    fin_cases k
    · exact hu6
    · exact hu10
    · exact hu15
  have he0 : ∀ k, e k ≠ 0 := by
    intro k h0
    have := hidx k
    rw [h0, hidx0] at this
    fin_cases k <;> simp at this
  set c : Fin 3 → K := fun _ => 1 with hc
  set P : MvPolynomial (SN M) K := stepsOp e c with hP
  have hcc : MvPowerSeries.constantCoeff ((P : MvPolynomial (SN M) K) : RowRing (SN M)) ≠ 0 := by
    have h1 := constantCoeff_stepsOp he0 c
    rw [MvPolynomial.constantCoeff_eq] at h1
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    rw [h1]
    exact one_ne_zero
  set Q : RowRing (SN M) := ((P : MvPolynomial (SN M) K) : RowRing (SN M))⁻¹ with hQdef
  have hQ : ((P : MvPolynomial (SN M) K) : RowRing (SN M)) * Q = 1 :=
    MvPowerSeries.mul_inv_cancel _ hcc
  set θ : Option Label := some labelOne with hθ
  set Λ : Labels := {θ} with hΛ
  set B : Λ → RowRing (SN M) := fun _ => Q with hB
  -- the identification `F = F_B`
  have hF' : F = basisSeed θ + ∑ k, c k • V (index (SN M) (e k)) F := by
    rw [Fin.sum_univ_three]
    simp only [hc, one_smul, hidx, basisSeed_one, θ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact hF.trans (by ring)
  have hB' : (fun j : Λ => if j.val = θ then Q else 0) = B := by
    funext j
    have : j.val = θ := Finset.mem_singleton.mp j.2
    simp only [hB, this, ↓reduceIte]
  have hid : action hs B = F := by
    rw [action_single_eq hs (Finset.mem_singleton_self θ) he0 c hQ hF0 hF', hB']
  -- the trace at `2`
  have hA : ∀ (i : Unit) (j : Λ), InverseEntry e ((fun _ : Unit => B) i j) := by
    intro i j
    refine Or.inr ⟨0, c, Q, ?_, ?_⟩
    · rw [← coe_stepsOp, mul_comm]
      exact hQ
    · rw [MvPowerSeries.monomial_zero_one, one_mul]
  have h2S : 2 ∈ SN M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hc' : ∀ k, ¬ 2 ∣ index (SN M) (e k) → ∃ r, index (SN M) (e k) = 15 ^ r := by
    intro k hk
    rw [hidx] at hk ⊢
    fin_cases k
    · exact absurd (by decide : 2 ∣ 6) hk
    · exact absurd (by decide : 2 ∣ 10) hk
    · exact ⟨1, rfl⟩
  have fin : (trace (fun _ : Unit => B) 2).Finite :=
    (Set.finite_singleton _).subset (trace_inverse hs (fun _ : Unit => B) e he0 hA h2S 15 hc').1
  -- the data of Corollary `firstpowers`
  have eqB : ∀ j : Λ, ((P : MvPolynomial (SN M) K) : RowRing (SN M)) * B j =
      (((1 : MvPolynomial (SN M) K)) : RowRing (SN M)) := fun j => by
    rw [MvPolynomial.coe_one]
    exact hQ
  have lcm : ∀ C : PowerBasis.Pol (SN M), (∀ j : Λ, P ∣ C) ↔ P ∣ C :=
    fun C => ⟨fun h => h ⟨θ, Finset.mem_singleton_self θ⟩, fun h _ => h⟩
  have hcoeff : ∀ x : SN M →₀ ℕ, P.coeff x =
      (if 0 = x then 1 else 0) - ((if u 6 = x then 1 else 0) + (if u 10 = x then 1 else 0) +
        (if u 15 = x then 1 else 0)) := by
    intro x
    simp only [hP, stepsOp, MvPolynomial.coeff_sub, MvPolynomial.coeff_one, Fin.sum_univ_three,
      hc, he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, one_mul]
  have ha : u 15 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    simp [h0_15, h6_15, h10_15]
  have pa : ∀ i ∈ P.support, index (SN M) i ≤ index (SN M) (u 15) := by
    intro i hi
    rw [MvPolynomial.mem_support_iff, hcoeff] at hi
    rw [hu15]
    by_cases h0 : 0 = i
    · rw [← h0, hidx0]; decide
    by_cases h6 : u 6 = i
    · rw [← h6, hu6]; decide
    by_cases h10 : u 10 = i
    · rw [← h10, hu10]; decide
    by_cases h15 : u 15 = i
    · rw [← h15, hu15]
    simp [h0, h6, h10, h15] at hi
  obtain ⟨hdeg, -, -⟩ := firstpowers_thin_case hs B (fun _ => P) (fun _ => 1) eqB
    (fun _ => isRelPrime_one_right) P lcm (constantCoeff_stepsOp he0 c) (u 15) ha pa N
    S100_sub Nat.prime_two fin v φ nz lt
  rw [hid, hu15] at hdeg
  exact hdeg

/-- **The example** (introduction): transcendence degree `94 = 100 − ⌊100/15⌋` for `F(α^n)`,
`1 ≤ n ≤ 100`. -/
theorem example_6_10_15 (F : Series) (hF0 : PowerSeries.constantCoeff F = 0)
    (hF : F = (PowerSeries.mk fun n => if n = 0 then (0 : K) else 1) + V 6 F + V 10 F + V 15 F)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 100) => powVal φ α F n.val) = 94 := by
  rw [example_6_10_15_N F hF0 hF v φ nz lt 100]
  norm_num

end
end CandidateI.Thin.Cons
