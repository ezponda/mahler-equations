import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Powers
import CandidateI.TwoForms
import ArticleOne.Transport104

/-!
# Corollary `firstpowers` in each case of Proposition `grid:convex`

`CandidateI.Powers` proves Corollary `firstpowers` (transcendence degree,
transcendence basis, ideal) in the first case of Proposition `grid:convex`
(support of `Δ` spanning at most two dimensions), at every contracting place.
The analytic input there is the rank-and-ideal statement for the finite lists of
dilates `V_n F_B`. This file isolates that input (`DilatesSpecialize`) and
proves the three conclusions from it, for any normed field (`degree_of`,
`basis_of`, `ideal_of`). Then:

* first case: the input holds at every contracting place (`spec_twoDirections`,
  from `BetaI.Symbols.atPlace`), so the generic theorems contain the results of
  `CandidateI.Powers`;
* second case (only the `ι`-entry of `B` is nonzero): the dilates are
  solutions with polynomial right-hand sides (`polynomialSolution_iota`), so
  the input is Theorem A(3) at the embedding. Here it is taken as the named
  premise `ThirdAtEmbeddingHypothesis` (`spec_iota`, `firstpowers_iota`). In the
  stable project it is `Transport104.thirdAtEmbedding`, whose proof uses
  input (b) (through `Port103.realQ`). That the stable theorem gives the
  premise is checked at the end of this file by an `example`, which adds no
  constant, so no theorem of this namespace uses input (b). Finite places are not
  covered in this case (no stable A(3) at finite places);
* third case (`B` satisfies the hypothesis of Theorem `thin`): the input is the
  named interface `ThinDilatesInterface`, the conclusion of Theorem `thin` for
  the lists of dilates of `F_B`; it is not proved here (`firstpowers_thin` is
  conditional on it).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI
open scoped Classical

namespace CandidateI.PowersCases
noncomputable section

open MvPolynomial CandidateI.Powers

variable {S : Alphabet} {Λ : Labels}

/-- The rank-and-ideal statement for the dilates `V_n g`, `n ∈ T`, at `α` in `φ`,
with the values `values51` (sums of the series at `φ α`). -/
def DilatesSpecialize {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series)
    (T : Finset ℕ) : Prop :=
  I4Descenso.Specialization.RankAndIdeal φ (fun n : ↥T => ArticleI.V n.val g) α
    (values51 φ α (fun n : ↥T => ArticleI.V n.val g))

/-- **Interface (third case of `grid:convex`).** The conclusion of Theorem `thin`
for every list of dilates `V_n F_B`, `n ∈ T ⊆ {1, …, N}`, at `α` in `φ`. This is
what the third case of the printed proof uses ("finitely many translations do not
change the limiting directions of the support"). Not proved here. -/
def ThinDilatesInterface {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series)
    (N : ℕ) : Prop :=
  ∀ T ⊆ Icc 1 N, DilatesSpecialize φ α g T

/-- **Premise (second case of `grid:convex`).** Theorem A(3) at a complex
embedding: rank and ideal of the values of solutions with polynomial
right-hand sides. Proved in the stable project as
`Transport104.thirdAtEmbedding`, through Matveev's bound. -/
def ThirdAtEmbeddingHypothesis : Prop :=
  ∀ {T : Alphabet}, PrimeSet T → ∀ (σ : K →+* ℂ) {α : K}, α ≠ 0 → ‖σ α‖ < 1 →
    ∀ {J : Type} [Fintype J] (f : J → Series), (∀ j, PolynomialSolution T (f j)) →
      I4Descenso.Specialization.RankAndIdeal σ f α
        (fun j => I4Descenso.Specialization.value σ (f j) (σ α))

theorem shiftSpec {F : Type} [NormedField F] (hs : PrimeSet S) (B : Λ → RowRing S)
    {T : Finset ℕ} {u : ℕ → Expn S} (hu : ∀ n ∈ T, index S (u n) = n) (φ : K →+* F) (α : K)
    (spec : DilatesSpecialize φ α (action hs B) T) :
    I4Descenso.Specialization.RankAndIdeal φ (fun n : ↥T => action hs (PowerBasis.shift B u n.val))
      α (values51 φ α (fun n : ↥T => action hs (PowerBasis.shift B u n.val))) := by
  have e : (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) =
      fun n => ArticleI.V n.val (action hs B) :=
    funext fun n => PowerBasis.shiftEq hs B u n.val (hu n n.2)
  rw [e]
  exact spec

/-- The transcendence degree `N - ⌊N/D⌋` of the values `F_B(α^n)`,
`1 ≤ n ≤ N`, from the specialization of the dilates. -/
theorem degree_of {F : Type} [NormedField F]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (φ : K →+* F) (α : K)
    (spec : DilatesSpecialize φ α (action hs B) (Icc 1 N)) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) =
      ((N - N / index S a : ℕ) : Cardinal) := by
  obtain ⟨u, hu⟩ := exists_labels hs sub
  have h := (shiftSpec hs B hu φ α spec).1
  have hcount := PowerBasis.count hs B den num eq red P lcm unit a ha pa N u hu
  rw [← values_eq hs B (fun n hn => (mem_Icc.mp hn).1) u hu φ α]
  exact h.trans (congrArg (fun m : ℕ => (m : Cardinal)) hcount)

/-- The values with `D ∤ n` are algebraically independent and form a
transcendence basis, from the specialization of the dilates. -/
theorem basis_of {F : Type} [NormedField F]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (φ : K →+* F) (α : K)
    (spec : ∀ T ⊆ Icc 1 N, DilatesSpecialize φ α (action hs B) T) :
    letI := φ.toAlgebra
    AlgebraicIndependent K
        (fun n : ↥(FirstPowers.kept N (index S a)) => powVal φ α (action hs B) n.val) ∧
      IsTranscendenceBasis K (fun n : ↥(FirstPowers.kept N (index S a)) =>
        (⟨powVal φ α (action hs B) n.val, IntermediateField.subset_adjoin K _
          ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
          IntermediateField.adjoin K
            (Set.range fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val))) := by
  let _ := φ.toAlgebra
  obtain ⟨u, hu⟩ := exists_labels hs sub
  have hD := indexPos hs a
  let T := FirstPowers.kept N (index S a)
  have hT (n : ℕ) (h : n ∈ T) : n ∈ Icc 1 N := (Finset.mem_sdiff.mp h).1
  have loc := shiftSpec hs B (fun n hn => hu n (hT n hn)) φ α (spec T fun n hn => hT n hn)
  have hker := loc.2
  beta_reduce at hker
  rw [values_eq hs B (fun n hn => (mem_Icc.mp (hT n hn)).1) u (fun n hn => hu n (hT n hn)) φ α]
    at hker
  -- the classes of the kept dilates are independent
  have li : LinearIndependent K (cl ∘ fun n : ↥T => action hs (PowerBasis.shift B u n.val)) := by
    have ind := PowerBasis.independent hs (PowerBasis.columns B) P
      (PowerBasis.columnKernel B den num eq red P lcm) a ha pa N u hu
    rw [Fintype.linearIndependent_iff] at ind ⊢
    intro c hc
    apply ind c
    have e : cl (∑ n : ↥T, c n • action hs (PowerBasis.shift B u n.val)) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Function.comp_apply] using hc
    have hr := (Submodule.Quotient.mk_eq_zero rational).mp e
    have hdv := (rational_iff hs B den num eq red P lcm unit (fun n : ↥T => u n.val) c).mp hr
    have hz := (PowerBasis.columnKernel B den num eq red P lcm _).mpr hdv
    simpa only [map_sum, map_smul] using hz
  rw [span_generators_eq_bot α li] at hker
  have alg : AlgebraicIndependent K
      (fun n : ↥T => powVal φ α (action hs B) n.val) :=
    algebraicIndependent_iff_ker_eq_bot.mpr hker
  refine ⟨alg, ?_⟩
  let A := IntermediateField.adjoin K
    (Set.range fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val)
  have algA : AlgebraicIndependent K (fun n : ↥T =>
      (⟨powVal φ α (action hs B) n.val, IntermediateField.subset_adjoin K _
        ⟨⟨n.val, hT n.val n.2⟩, rfl⟩⟩ : A)) :=
    AlgebraicIndependent.of_comp A.val alg
  refine algA.isTranscendenceBasis_of_trdeg_le_of_finite ?_
  have deg := degree_of hs B den num eq red P lcm unit a ha pa N sub φ α (spec _ subset_rfl)
  change Algebra.trdeg K A = _ at deg
  exact (deg.trans (by rw [Cardinal.mk_coe_finset, FirstPowers.card_kept _ _ hD])).le

/-- The ideal of relations among `F_B(α^n)`, `1 ≤ n ≤ N`, is generated by the
`⌊N/D⌋` rows, from the specialization of the dilates. `α` must not be a root of
unity (automatic at a contracting point, `not_torsion`). -/
theorem ideal_of {F : Type} [NormedField F]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (φ : K →+* F) {α : K}
    (lt : ‖φ α‖ < 1)
    (spec : DilatesSpecialize φ α (action hs B) (Icc 1 N)) :
    letI := φ.toAlgebra
    ∃ k : ℕ → K,
      RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) :
          MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom =
        Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)} := by
  let _ := φ.toAlgebra
  obtain ⟨u, hu⟩ := exists_labels hs sub
  have hD := indexPos hs a
  let f : ↥(Icc 1 N) → Series := fun n => action hs (PowerBasis.shift B u n.val)
  have loc := shiftSpec hs B hu φ α spec
  have hker0 := loc.2
  beta_reduce at hker0
  have hker : RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) :
      MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom =
      Ideal.span (generators f α) := by
    rw [← values_eq hs B (fun n hn => (mem_Icc.mp hn).1) u hu φ α]
    exact hker0
  -- the rows are affine relations
  have rowGen (m : ℕ) : ∃ k, m ∈ Icc 1 (N / index S a) →
      RegularValue (∑ n, rowCoeff P N m n • f n) α k := by
    by_cases hm : m ∈ Icc 1 (N / index S a)
    · obtain ⟨k, hk⟩ : ∃ k, RegularValue (∑ n, rowCoeff P N m n • f n) α k := by
        apply regular_of_allowed _ (not_torsion φ lt)
        choose w hw using fun j => Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
        have e : ∑ n, rowCoeff P N m n • f n =
            action hs (fun j => ((PowerBasis.term (u m) * w j : PowerBasis.Pol S) : RowRing S)) := by
          rw [show (∑ n, rowCoeff P N m n • f n) = action hs (fun j => ∑ n : ↥(Icc 1 N),
              rowCoeff P N m n • PowerBasis.shift B u n.val j) from
            (actionCombination hs (fun n : ↥(Icc 1 N) => PowerBasis.shift B u n.val) _).symm]
          congr 1
          funext j
          have := sum_rowCoeff hs P pa hu hm
          calc ∑ n : ↥(Icc 1 N), rowCoeff P N m n • PowerBasis.shift B u n.val j
              = ((∑ n : ↥(Icc 1 N), rowCoeff P N m n • PowerBasis.term (u n.val) :
                  PowerBasis.Pol S) : RowRing S) * B j := by
                change _ = rowInclusion S _ * B j
                simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
                rfl
            _ = ((PowerBasis.term (u m) * w j : PowerBasis.Pol S) : RowRing S) := by
                rw [this, MvPolynomial.coe_mul, mul_assoc, hw j, MvPolynomial.coe_mul]
        rw [e, polynomialAction]
        exact expressionAllowed hs _
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose k hk using rowGen
  have rowKer : Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)} ≤
      Ideal.span (generators f α) := by
    rw [Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact Ideal.subset_span ⟨rowCoeff P N m, k m, hk m hm, rfl⟩
  refine ⟨k, hker.trans (le_antisymm ?_ rowKer)⟩
  -- every affine relation is a combination of rows
  rw [Ideal.span_le]
  rintro p ⟨c, k₀, hk₀, rfl⟩
  have hr : ∑ n, c n • f n ∈ rational := by
    obtain ⟨Np, Dp, h, _⟩ := hk₀
    exact ⟨Np, Dp, h⟩
  obtain ⟨Q, hQ⟩ := (rational_iff hs B den num eq red P lcm unit
    (fun n : ↥(Icc 1 N) => u n.val) c).mp hr
  -- the exponents of `Q` have index at most `N / D`
  have small : ∀ b ∈ Q.support, index S b ∈ Icc 1 (N / index S a) := by
    intro b hb
    obtain ⟨bm, hbm, qb⟩ := exists_max_image Q.support (index S) ⟨b, hb⟩
    have hab := PowerBasis.endTerm hs ha hbm pa qb
    rw [← hQ, mem_support_iff] at hab
    have : ∃ n : ↥(Icc 1 N), u n.val = a + bm := by
      by_contra hne
      simp only [not_exists] at hne
      apply hab
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [PowerBasis.term, MvPolynomial.coeff_monomial, hne n]
    obtain ⟨n, hn⟩ := this
    have le : index S a * index S bm ≤ N := by
      rw [← indexAdd, ← hn, hu n.val n.2]
      exact (mem_Icc.mp n.2).2
    refine mem_Icc.mpr ⟨indexPos hs b, (qb b hb).trans ?_⟩
    exact (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact le)
  have ub (b : Expn S) (hb : b ∈ Q.support) : u (index S b) = b := by
    apply indexInj hs
    refine hu _ (mem_Icc.mpr ⟨indexPos hs b, ?_⟩)
    exact (mem_Icc.mp (small b hb)).2.trans (Nat.div_le_self _ _)
  -- the coefficient vector is the combination of the rows
  have hc : c = fun n => ∑ b ∈ Q.support, Q.coeff b * rowCoeff P N (index S b) n := by
    apply eq_of_sum_term hu
    rw [hQ]
    have rhs : ∑ n : ↥(Icc 1 N), (∑ b ∈ Q.support, Q.coeff b * rowCoeff P N (index S b) n) •
        PowerBasis.term (u n.val) =
        ∑ b ∈ Q.support, Q.coeff b • (PowerBasis.term (u (index S b)) * P) := by
      simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.smul_sum, sum_rowCoeff hs P pa hu (small b hb)]
    rw [rhs]
    conv_lhs => rw [Q.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ub b hb, PowerBasis.term,
      show monomial b (Q.coeff b) = Q.coeff b • monomial b (1 : K) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      mul_smul_comm, mul_comm]
  -- the constant is fixed by evaluation
  let s := ∑ b ∈ Q.support, Q.coeff b * k (index S b)
  have comb : affine c s =
      ∑ b ∈ Q.support, C (Q.coeff b) * row P N (index S b) (k (index S b)) := by
    rw [hc]
    exact affine_sum Q.support _ (fun b => rowCoeff P N (index S b)) _
  have inSpan : affine c s ∈
      Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)} := by
    rw [comb]
    exact Ideal.sum_mem _ fun b hb =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨index S b, small b hb, rfl⟩)
  have genKer : affine c k₀ ∈ Ideal.span (generators f α) :=
    Ideal.subset_span ⟨c, k₀, hk₀, rfl⟩
  have diff : affine c k₀ - affine c s = C (s - k₀) := by
    simp only [affine, map_sub]
    ring
  have hz : C (s - k₀) ∈ RingHom.ker (aeval (fun n : ↥(Icc 1 N) =>
      powVal φ α (action hs B) n.val) :
        MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom := by
    rw [hker, ← diff]
    exact Ideal.sub_mem _ genKer (rowKer inSpan)
  rw [RingHom.mem_ker] at hz
  change aeval _ (C (s - k₀)) = 0 at hz
  rw [aeval_C, RingHom.algebraMap_toAlgebra, map_eq_zero_iff φ φ.injective,
    sub_eq_zero] at hz
  rw [← hz]
  exact inSpan

/-- **First case of `grid:convex`** (support of `Δ` spanning at most two
dimensions): the dilates specialize at every contracting place. -/
theorem spec_twoDirections {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (hd : Bridge.dim P.support ≤ 2)
    {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {T : Finset ℕ} (pos : ∀ n ∈ T, 0 < n) (sub : ∀ n ∈ T, n.primeFactors ⊆ S) :
    DilatesSpecialize φ α (action hs B) T := by
  have lab (n : ℕ) : ∃ e : Expn S, n ∈ T → index S e = n := by
    by_cases h : n ∈ T
    · obtain ⟨e, he⟩ := indexCovers hs (pos n h) (sub n h)
      exact ⟨e, fun _ => he⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose u hu using lab
  have clear (n : ↥T) (j : Λ) :
      ∃ b : PowerBasis.Pol S, (P : RowRing S) * PowerBasis.shift B u n.val j = b := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
    refine ⟨PowerBasis.term (u n.val) * w, ?_⟩
    rw [show PowerBasis.shift B u n.val j = (PowerBasis.term (u n.val) : RowRing S) * B j from rfl,
      mul_left_comm, hw, MvPolynomial.coe_mul]
  have h := (Symbols.atPlace hs (fun n : ↥T => PowerBasis.shift B u n.val) P unit clear hd v φ
    nz lt).1
  have e : (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) =
      fun n => ArticleI.V n.val (action hs B) :=
    funext fun n => PowerBasis.shiftEq hs B u n.val (hu n n.2)
  rw [e] at h
  exact h

/-- A polynomial operator applied to the `ι`-seed `z` gives a polynomial. -/
theorem applyOp_X_polynomial (hs : PrimeSet S) (Q : MvPolynomial S K) :
    ∃ R : Polynomial K, applyOp S Q PowerSeries.X = (R : Series) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    refine ⟨Polynomial.C c * Polynomial.X ^ index S a, ?_⟩
    rw [TwoForms.applyOp_monomial, VX (indexPos hs a).ne', Polynomial.coe_mul, Polynomial.coe_C,
      PowerSeries.smul_eq_C_mul]
  | add P Q hP hQ =>
    obtain ⟨R, hR⟩ := hP
    obtain ⟨R', hR'⟩ := hQ
    exact ⟨R + R', by rw [opAdd, hR, hR', Polynomial.coe_add]⟩

/-- **Second case of `grid:convex`.** If only the `ι`-entry of `B` is nonzero
and a polynomial `P ≠ 0` clears every entry, then `F_B` is a solution with a
polynomial right-hand side. -/
theorem polynomialSolution_iota (hs : PrimeSet S) (B : Λ → RowRing S) (P : PowerBasis.Pol S)
    (hP : P ≠ 0) (clear : ∀ j, ∃ b : PowerBasis.Pol S, (P : RowRing S) * B j = b)
    (iota : ∀ j : Λ, j.val ≠ none → B j = 0) :
    PolynomialSolution S (action hs B) := by
  choose w hw using clear
  refine ⟨hs, action_zero hs B, P, hP, ?_⟩
  rw [action_clear hs B P w hw, expression]
  have each (j : Λ) : ∃ R : Polynomial K, applyOp S (w j) (basisSeed j.val) = (R : Series) := by
    by_cases hj : j.val = none
    · rw [hj, show basisSeed none = (PowerSeries.X : Series) from impulseSeed]
      exact applyOp_X_polynomial hs (w j)
    · have hz : w j = 0 := by
        have h := hw j
        rw [iota j hj, mul_zero] at h
        exact (MvPolynomial.coe_eq_zero_iff (σ := S) (R := K)).mp h.symm
      exact ⟨0, by rw [hz, opZero, Polynomial.coe_zero]⟩
  choose R hR using each
  refine ⟨∑ j, R j, ?_⟩
  rw [Finset.sum_congr rfl fun j _ => hR j]
  exact (map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) R Finset.univ).symm

/-- **Second case of `grid:convex`**: the dilates specialize at every complex
embedding `σ` with `0 < |σ α| < 1`, given Theorem A(3) at the embedding. -/
theorem spec_iota (third : ThirdAtEmbeddingHypothesis)
    (hs : PrimeSet S) (B : Λ → RowRing S) (P : PowerBasis.Pol S) (hP : P ≠ 0)
    (clear : ∀ j, ∃ b : PowerBasis.Pol S, (P : RowRing S) * B j = b)
    (iota : ∀ j : Λ, j.val ≠ none → B j = 0)
    (σ : K →+* ℂ) {α : K} (nz : α ≠ 0) (lt : ‖σ α‖ < 1)
    {T : Finset ℕ} (pos : ∀ n ∈ T, 0 < n) (sub : ∀ n ∈ T, n.primeFactors ⊆ S) :
    DilatesSpecialize σ α (action hs B) T := by
  have lab (n : ℕ) : ∃ e : Expn S, n ∈ T → index S e = n := by
    by_cases h : n ∈ T
    · obtain ⟨e, he⟩ := indexCovers hs (pos n h) (sub n h)
      exact ⟨e, fun _ => he⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose u hu using lab
  have sol (n : ↥T) : PolynomialSolution S (action hs (PowerBasis.shift B u n.val)) := by
    refine polynomialSolution_iota hs _ P hP (fun j => ?_) (fun j hj => ?_)
    · obtain ⟨w, hw⟩ := clear j
      refine ⟨PowerBasis.term (u n.val) * w, ?_⟩
      rw [show PowerBasis.shift B u n.val j = (PowerBasis.term (u n.val) : RowRing S) * B j
        from rfl, mul_left_comm, hw, MvPolynomial.coe_mul]
    · rw [show PowerBasis.shift B u n.val j = (PowerBasis.term (u n.val) : RowRing S) * B j
        from rfl, iota j hj, mul_zero]
  have h : I4Descenso.Specialization.RankAndIdeal σ
      (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) α
      (values51 σ α (fun n : ↥T => action hs (PowerBasis.shift B u n.val))) :=
    third hs σ nz lt (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) sol
  have e : (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) =
      fun n => ArticleI.V n.val (action hs B) :=
    funext fun n => PowerBasis.shiftEq hs B u n.val (hu n n.2)
  rw [e] at h
  exact h

/-- **Corollary `firstpowers`, second case of `grid:convex`** (only the `ι`-entry
of `B` is nonzero), at every complex embedding `σ` with `0 < |σ α| < 1`,
conditional on Theorem A(3) at the embedding (`ThirdAtEmbeddingHypothesis`):
transcendence degree `N - ⌊N/D⌋`, the values with `D ∤ n` form a transcendence
basis, and the `⌊N/D⌋` rows generate the ideal of relations. -/
theorem firstpowers_iota (third : ThirdAtEmbeddingHypothesis)
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (iota : ∀ j : Λ, j.val ≠ none → B j = 0)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    (σ : K →+* ℂ) {α : K} (nz : α ≠ 0) (lt : ‖σ α‖ < 1) :
    PowerBasis.degreeAt σ (fun n : ↥(Icc 1 N) => powVal σ α (action hs B) n.val) =
        ((N - N / index S a : ℕ) : Cardinal) ∧
      (letI := σ.toAlgebra
      AlgebraicIndependent K
          (fun n : ↥(FirstPowers.kept N (index S a)) => powVal σ α (action hs B) n.val) ∧
        IsTranscendenceBasis K (fun n : ↥(FirstPowers.kept N (index S a)) =>
          (⟨powVal σ α (action hs B) n.val, IntermediateField.subset_adjoin K _
            ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
            IntermediateField.adjoin K
              (Set.range fun n : ↥(Icc 1 N) => powVal σ α (action hs B) n.val)))) ∧
      (letI := σ.toAlgebra
      ∃ k : ℕ → K,
        RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal σ α (action hs B) n.val) :
            MvPolynomial ↥(Icc 1 N) K →ₐ[K] ℂ).toRingHom =
          Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)}) := by
  have hP : P ≠ 0 := by rintro rfl; simp at unit
  have clear (j : Λ) : ∃ b : PowerBasis.Pol S, (P : RowRing S) * B j = b :=
    Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
  have spec (T : Finset ℕ) (hT : T ⊆ Icc 1 N) : DilatesSpecialize σ α (action hs B) T :=
    spec_iota third hs B P hP clear iota σ nz lt (fun n hn => (mem_Icc.mp (hT hn)).1)
      (fun n hn => sub n (hT hn))
  exact ⟨degree_of hs B den num eq red P lcm unit a ha pa N sub σ α (spec _ subset_rfl),
    basis_of hs B den num eq red P lcm unit a ha pa N sub σ α spec,
    ideal_of hs B den num eq red P lcm unit a ha pa N sub σ lt (spec _ subset_rfl)⟩

/-- **Corollary `firstpowers`, third case of `grid:convex`** (`B` satisfies the
hypothesis of Theorem `thin`), at any place, **conditional** on the interface
`ThinDilatesInterface` (the conclusion of Theorem `thin` for the lists of
dilates). -/
theorem firstpowers_thin {F : Type} [NormedField F]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    (φ : K →+* F) {α : K} (lt : ‖φ α‖ < 1)
    (thin : ThinDilatesInterface φ α (action hs B) N) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) =
        ((N - N / index S a : ℕ) : Cardinal) ∧
      (letI := φ.toAlgebra
      AlgebraicIndependent K
          (fun n : ↥(FirstPowers.kept N (index S a)) => powVal φ α (action hs B) n.val) ∧
        IsTranscendenceBasis K (fun n : ↥(FirstPowers.kept N (index S a)) =>
          (⟨powVal φ α (action hs B) n.val, IntermediateField.subset_adjoin K _
            ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
            IntermediateField.adjoin K
              (Set.range fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val)))) ∧
      (letI := φ.toAlgebra
      ∃ k : ℕ → K,
        RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) :
            MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom =
          Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)}) :=
  ⟨degree_of hs B den num eq red P lcm unit a ha pa N sub φ α (thin _ subset_rfl),
    basis_of hs B den num eq red P lcm unit a ha pa N sub φ α thin,
    ideal_of hs B den num eq red P lcm unit a ha pa N sub φ lt (thin _ subset_rfl)⟩

/-- The premise `ThirdAtEmbeddingHypothesis` is the stable Theorem A(3) at a complex
embedding, `Transport104.thirdAtEmbedding` (proof through Matveev's bound, `Port103.realQ`).
Checked by the kernel; no constant is added. -/
example [ExternalInput.Logarithms] : ThirdAtEmbeddingHypothesis := by
  intro T hT σ α hα lt J _ f sol
  exact (Transport104.thirdAtEmbedding hT σ hα lt f sol).2.1

end
end CandidateI.PowersCases
