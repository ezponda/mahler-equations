import CandidateI.Printed.JetClasses
import CandidateI.Directions

/-!
# Corollary 16.2 (`firstpowers`), derivatives

Article I, Section 16 (`grids.tex`, lines 80 to 85): "If `B` has a single nonzero entry, at a seed
`Θ_{k,χ}`, then adjoining the Euler or the ordinary derivatives through order `J` at the same arguments
multiplies the transcendence degree by `J + 1`, and the entries with `D ∤ n` still form a transcendence
basis."

The entry of `B` is `b`, at the seed `Θ = some θ`, with reduced fraction `num / P`, `P(0) = 1`, so that
`Δ = P`; `a` is the exponent of `P` of largest index `D = s(a)`; `S` contains the primes up to `N`. With
`F = F_B`, `z^j D^j F = ∑_i s(j,i) θ^i F`, `s(j,i)` the coefficients of `X (X-1) ⋯ (X-j+1)`.

* `jets_two_directions`, `jets_thin`: values at `α^n`, first and third case of Proposition 16.1. (In the
  second case the nonzero entry is at `ι`, which is not a seed `Θ_{k,χ}`.)
* `jets_functions`: the functions `(θ^j F)(z^n)` and `(D^j F)(z^n)` over `k(z)`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S : Alphabet}

/-! ### Ordinary and Euler derivatives -/

/-- The coefficient of `X^i` in `X (X - 1) ⋯ (X - j + 1)`. -/
def stirling (j i : ℕ) : K := (descPochhammer K j).coeff i

theorem stirling_self (j : ℕ) : stirling j j = 1 := by
  have h := (monic_descPochhammer K j).coeff_natDegree
  rwa [descPochhammer_natDegree] at h

theorem falling (j r : ℕ) :
    ((r.descFactorial j : ℕ) : K) = ∑ i ∈ range (j + 1), stirling j i * (r : K) ^ i := by
  rw [← descPochhammer_eval_eq_descFactorial, Polynomial.eval_eq_sum_range, descPochhammer_natDegree]
  rfl

/-- The ordinary derivative of order `j`. -/
def ordinary (j : ℕ) (g : Series) : Series := (fun f : Series => PowerSeries.derivative f)^[j] g

/-- `z^j D^j g = ∑_{i ≤ j} s(j,i) θ^i g`. -/
theorem ordinary_euler (j : ℕ) (g : Series) :
    (PowerSeries.X : Series) ^ j * ordinary j g = ∑ i ∈ range (j + 1), stirling j i • euler i g := by
  refine PowerSeries.ext fun r => ?_
  have right : PowerSeries.coeff r (∑ i ∈ range (j + 1), stirling j i • euler i g) =
      ((r.descFactorial j : ℕ) : K) * PowerSeries.coeff r g := by
    rw [map_sum, falling, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, coeffEuler, eulerLet, mul_assoc]
  rw [right, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · have e := PowerSeries.coeff_iterate_derivative g j (r - j)
    rw [← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel h] at e
    exact e
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h), Nat.cast_zero, zero_mul]

/-- The same identity, term by term, at a point `z` of the image field. -/
theorem term_ordinary {F : Type} [NormedField F] (φ : K →+* F) (z : F) (j : ℕ) (g : Series) (r : ℕ) :
    placeTerm φ z ((PowerSeries.X : Series) ^ j * ordinary j g) r =
      ∑ i ∈ range (j + 1), φ (stirling j i) * placeTerm φ z (euler i g) r := by
  rw [ordinary_euler, placeTerm, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, placeTerm, mul_assoc]

/-- The series of the ordinary derivatives converge absolutely where the ones of the Euler derivatives
do, outside `0`. -/
theorem ordinary_summable {F : Type} [NormedField F] (φ : K →+* F) {z : F} (z0 : z ≠ 0) {g : Series}
    (conv : ∀ i, Summable fun r => ‖placeTerm φ z (euler i g) r‖) (j : ℕ) :
    Summable fun r => ‖placeTerm φ z (ordinary j g) r‖ := by
  have total : Summable fun r => ‖placeTerm φ z ((PowerSeries.X : Series) ^ j * ordinary j g) r‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (summable_sum (s := range (j + 1)) fun i _ => (conv i).mul_left ‖φ (stirling j i)‖)
    rw [term_ordinary]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  refine (summable_congr fun r => ?_).mpr
    (((summable_nat_add_iff j).mpr total).mul_left ‖z ^ j‖⁻¹)
  have e : placeTerm φ z ((PowerSeries.X : Series) ^ j * ordinary j g) (r + j) =
      z ^ j * placeTerm φ z (ordinary j g) r := by
    simp only [placeTerm, PowerSeries.coeff_X_pow_mul]
    ring
  rw [e, norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (pow_ne_zero j z0))]

/-! ### The conclusion and the change of generators -/

/-- The conclusion for a doubly indexed list `y n j`, `1 ≤ n ≤ N`, `j ≤ J`: transcendence degree
`(J + 1)(N - ⌊N/D⌋)`, and the entries with `D ∤ n` form a transcendence basis. -/
def JetConclusion (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] (D N J : ℕ)
    (y : ℕ → ℕ → E) : Prop :=
  Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range fun t : ↥(Icc 1 N) × Fin (J + 1) => y t.1.val t.2.val)) =
      (((J + 1) * (N - N / D) : ℕ) : Cardinal) ∧
    IsTranscendenceBasis F (fun t : ↥(BetaI.FirstPowers.kept N D) × Fin (J + 1) =>
      (⟨y t.1.val t.2.val, IntermediateField.subset_adjoin F _
        ⟨(⟨t.1.val, (Finset.mem_sdiff.mp t.1.2).1⟩, t.2), rfl⟩⟩ :
        IntermediateField.adjoin F
          (Set.range fun t : ↥(Icc 1 N) × Fin (J + 1) => y t.1.val t.2.val)))

theorem jet_conclusion_of {F E : Type} [Field F] [Field E] [Algebra F E] {D N J : ℕ} (hD : 0 < D)
    {y : ℕ → ℕ → E}
    (deg : Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range fun t : ↥(Icc 1 N) × Fin (J + 1) => y t.1.val t.2.val)) =
      (((J + 1) * (N - N / D) : ℕ) : Cardinal))
    (ai : AlgebraicIndependent F
      (fun t : ↥(BetaI.FirstPowers.kept N D) × Fin (J + 1) => y t.1.val t.2.val)) :
    JetConclusion F D N J y := by
  let A := IntermediateField.adjoin F
    (Set.range fun t : ↥(Icc 1 N) × Fin (J + 1) => y t.1.val t.2.val)
  have algA : AlgebraicIndependent F (fun t : ↥(BetaI.FirstPowers.kept N D) × Fin (J + 1) =>
      (⟨y t.1.val t.2.val, IntermediateField.subset_adjoin F _
        ⟨(⟨t.1.val, (Finset.mem_sdiff.mp t.1.2).1⟩, t.2), rfl⟩⟩ : A)) :=
    AlgebraicIndependent.of_comp A.val ai
  refine ⟨deg, algA.isTranscendenceBasis_of_trdeg_le_of_finite ?_⟩
  refine (deg.trans ?_).le
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    BetaI.FirstPowers.card_kept _ _ hD, mul_comm]

/-- A triangular change of the second index does not change the field. -/
theorem adjoin_triangular {F E I : Type} [Field F] [Field E] [Algebra F E] {J : ℕ} (e d : I → ℕ → E)
    (c : I → ℕ → F) (s : ℕ → ℕ → F) (hc : ∀ n j, c n j ≠ 0) (one : ∀ j, s j j = 1)
    (h : ∀ n j, algebraMap F E (c n j) * d n j =
      ∑ i ∈ range (j + 1), algebraMap F E (s j i) * e n i) :
    IntermediateField.adjoin F (Set.range fun t : I × Fin (J + 1) => d t.1 t.2.val) =
      IntermediateField.adjoin F (Set.range fun t : I × Fin (J + 1) => e t.1 t.2.val) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨n, j⟩, rfl⟩
    let M := IntermediateField.adjoin F (Set.range fun t : I × Fin (J + 1) => e t.1 t.2.val)
    have mem (i : ℕ) (hi : i < J + 1) : e n i ∈ M :=
      IntermediateField.subset_adjoin F _ ⟨(n, ⟨i, hi⟩), rfl⟩
    have sum : algebraMap F E (c n j.val) * d n j.val ∈ M := by
      rw [h]
      refine sum_mem fun i hi => mul_mem (M.algebraMap_mem _) (mem i ?_)
      have := Finset.mem_range.mp hi
      omega
    have := mul_mem (M.algebraMap_mem (c n j.val)⁻¹) sum
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc n j.val), map_one, one_mul] at this
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨n, ⟨j, hj⟩⟩, rfl⟩
    let M := IntermediateField.adjoin F (Set.range fun t : I × Fin (J + 1) => d t.1 t.2.val)
    have key : ∀ j, j < J + 1 → e n j ∈ M := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have eq := h n j
        rw [Finset.sum_range_succ, one, map_one, one_mul] at eq
        have e' : e n j = algebraMap F E (c n j) * d n j -
            ∑ i ∈ range j, algebraMap F E (s j i) * e n i := by
          rw [eq]
          ring
        rw [e']
        refine sub_mem (mul_mem (M.algebraMap_mem _)
          (IntermediateField.subset_adjoin F _ ⟨(n, ⟨j, hj⟩), rfl⟩)) (sum_mem fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        exact mul_mem (M.algebraMap_mem _) (ih i hi' (hi'.trans hj))
    exact key j hj

/-- The conclusion passes through a triangular change of the second index. -/
theorem JetConclusion.change {F E : Type} [Field F] [Field E] [Algebra F E] {D N J : ℕ} (hD : 0 < D)
    {e d : ℕ → ℕ → E} (hyp : JetConclusion F D N J e) (c : ℕ → ℕ → F) (s : ℕ → ℕ → F)
    (hc : ∀ n j, c n j ≠ 0) (one : ∀ j, s j j = 1)
    (h : ∀ n ∈ Icc 1 N, ∀ j, algebraMap F E (c n j) * d n j =
      ∑ i ∈ range (j + 1), algebraMap F E (s j i) * e n i) : JetConclusion F D N J d := by
  have full := adjoin_triangular (J := J) (fun n : ↥(Icc 1 N) => e n.val) (fun n => d n.val)
    (fun n => c n.val) s (fun n => hc n.val) one fun n => h n.val n.2
  have part := adjoin_triangular (J := J) (fun n : ↥(BetaI.FirstPowers.kept N D) => e n.val)
    (fun n => d n.val) (fun n => c n.val) s (fun n => hc n.val) one
    fun n => h n.val (Finset.mem_sdiff.mp n.2).1
  refine jet_conclusion_of hD ?_ ?_
  · rw [full]
    exact hyp.1
  · have base := independent_val hyp.2.1
    exact independent_change
      (y := fun t : ↥(BetaI.FirstPowers.kept N D) × Fin (J + 1) => e t.1.val t.2.val) base part

section Data

variable (hs : PrimeSet S) (θ : Label) (b : RowRing S) (P num : MvPolynomial S K)
  (eq : (P : RowRing S) * b = num) (red : IsRelPrime P num) (unit : constantCoeff P = 1)
  (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (J N : ℕ)
  {u : ℕ → Expn S} (hu : ∀ n ∈ Icc 1 N, index S (u n) = n)

/-- The list `V_n θ^j F_B` over an index set with labels `(n i, j i)`. -/
def jetList {I : Type} (θ : Label) (b : RowRing S) (J : ℕ) (u : ℕ → Expn S) (n : I → ℕ)
    (j : I → Fin (J + 1)) (i : I) :
    transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val) → RowRing S :=
  PowerBasis.shift (jetRows θ b J (j i)) u (n i)

include eq red unit ha pa hu in
/-- If the transcendence degree of every sublist is the class rank, the conclusion holds. -/
theorem jets_of_degrees {F E : Type} [Field F] [Field E] [Algebra F E] (y : ℕ → ℕ → E)
    (deg : ∀ (I : Type) [Fintype I] (n : I → ℕ) (j : I → Fin (J + 1)), (∀ i, n i ∈ Icc 1 N) →
      Algebra.trdeg F (IntermediateField.adjoin F (Set.range fun i => y (n i) (j i).val)) =
        (ArticleI.classRank (fun i => action hs (jetList θ b J u n j i)) : Cardinal)) :
    JetConclusion F (index S a) N J y := by
  refine jet_conclusion_of (indexPos hs a) ?_ (independent_of_degree
    (fun t => IntermediateField.subset_adjoin F _ (Set.mem_range_self t)) rfl ?_)
  · rw [deg (↥(Icc 1 N) × Fin (J + 1)) (fun t => t.1.val) (fun t => t.2) fun t => t.1.2]
    exact congrArg (Nat.cast (R := Cardinal)) (joint_rank hs θ b P num eq red unit a ha pa J N hu)
  · rw [deg (↥(BetaI.FirstPowers.kept N (index S a)) × Fin (J + 1)) (fun t => t.1.val) (fun t => t.2)
      fun t => (Finset.mem_sdiff.mp t.1.2).1]
    refine le_of_eq ?_
    rw [Cardinal.mk_fintype]
    exact congrArg (Nat.cast (R := Cardinal))
      (finrank_span_eq_card (joint_independent hs θ b P num eq red unit a ha pa J N hu)).symm

include eq in
theorem jet_clear (j : Fin (J + 1)) (l) :
    ∃ w : MvPolynomial S K, (eulerPolynomial S j.val P : RowRing S) * jetRows θ b J j l = w :=
  Symbols.clear_of_dvd (jet_eq θ b P num eq J j l) ((jet_lcm θ P J j _).mpr dvd_rfl l)

include eq unit in
/-- Every Euler derivative of `F_B` is a solution. -/
theorem jet_solution (i : ℕ) : SolutionOn S (euler i (single hs θ b)) := by
  have e := jet_action hs θ b i (Fin.last i)
  rw [Fin.val_last] at e
  rw [← e]
  refine solutions hs (fun _ : Unit => jetRows θ b i (Fin.last i)) (fun _ l => ?_) ()
  obtain ⟨w, hw⟩ := jet_clear θ b P num eq i (Fin.last i) l
  exact ⟨w, _, constant_euler _ unit, hw⟩

/-- The dilate `V_n θ^j F_B` as an action. -/
theorem jet_dilate (j : Fin (J + 1)) {n : ℕ} (hn : index S (u n) = n) :
    action hs (PowerBasis.shift (jetRows θ b J j) u n) = V n (euler j.val (single hs θ b)) := by
  rw [PowerBasis.shiftEq hs _ u n hn, jet_action]

/-! ### Values -/

section Place

variable {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K}

include eq unit in
/-- `(α^n)^j F^{(j)}(α^n) = ∑_{i ≤ j} s(j,i) (θ^i F)(α^n)`. -/
theorem value_ordinary (lt : ‖φ α‖ < 1) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    φ ((α ^ n) ^ j) * powVal φ α (ordinary j (single hs θ b)) n =
      ∑ i ∈ range (j + 1), φ (stirling j i) * powVal φ α (euler i (single hs θ b)) n := by
  let g := single hs θ b
  have hz : ‖φ (α ^ n)‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt hn.ne'
  have conv (i : ℕ) : HasSum (placeTerm φ (φ (α ^ n)) (euler i g)) (powVal φ α (euler i g) n) :=
    hasValues51 hs (fun _ : Unit => jet_solution hs θ b P num eq unit i) φ hz ()
  have total : HasSum (placeTerm φ (φ (α ^ n)) ((PowerSeries.X : Series) ^ j * ordinary j g))
      (∑ i ∈ range (j + 1), φ (stirling j i) * powVal φ α (euler i g) n) := by
    have h := hasSum_sum (s := range (j + 1)) fun i _ => (conv i).mul_left (φ (stirling j i))
    have e : placeTerm φ (φ (α ^ n)) ((PowerSeries.X : Series) ^ j * ordinary j g) =
        fun r => ∑ i ∈ range (j + 1), φ (stirling j i) * placeTerm φ (φ (α ^ n)) (euler i g) r :=
      funext fun r => term_ordinary φ _ j g r
    rw [e]
    exact h
  have low : ∀ r ∈ range j,
      placeTerm φ (φ (α ^ n)) ((PowerSeries.X : Series) ^ j * ordinary j g) r = 0 := by
    intro r hr
    rw [placeTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hr)),
      map_zero, zero_mul]
  rw [← total.tsum_eq, ← total.summable.sum_add_tsum_nat_add j, Finset.sum_eq_zero low, zero_add, powVal,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [placeTerm, PowerSeries.coeff_X_pow_mul, map_pow]
  ring

include eq red unit ha pa hu in
/-- Values, from the specialization of the lists of dilates. -/
theorem jets_of_specialization (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (spec : ∀ (I : Type) [Fintype I] (n : I → ℕ) (j : I → Fin (J + 1)), (∀ i, n i ∈ Icc 1 N) →
      I4Descenso.Specialization.RankAndIdeal φ (fun i => action hs (jetList θ b J u n j i)) α
        (values51 φ α fun i => action hs (jetList θ b J u n j i))) :
    letI := φ.toAlgebra
    JetConclusion K (index S a) N J (fun n j => powVal φ α (euler j (single hs θ b)) n) ∧
      JetConclusion K (index S a) N J (fun n j => powVal φ α (ordinary j (single hs θ b)) n) := by
  let _ := φ.toAlgebra
  have first : JetConclusion K (index S a) N J
      (fun n j => powVal φ α (euler j (single hs θ b)) n) := by
    refine jets_of_degrees hs θ b P num eq red unit a ha pa J N hu _ fun I _ n j hn => ?_
    have h := (spec I n j hn).1
    have e : (values51 φ α fun i => action hs (jetList θ b J u n j i)) =
        fun i => powVal φ α (euler (j i).val (single hs θ b)) (n i) := by
      funext i
      rw [values51, jetList, jet_dilate hs θ b J (j i) (hu _ (hn i))]
      exact PowerBasis.powerValue φ α _ (n i) (mem_Icc.mp (hn i)).1
    rw [e] at h
    exact h
  refine ⟨first, first.change (indexPos hs a) (fun n j => (α ^ n) ^ j) stirling
    (fun n j => pow_ne_zero _ (pow_ne_zero _ nz)) stirling_self fun n hn j => ?_⟩
  exact value_ordinary hs θ b P num eq unit φ lt (mem_Icc.mp hn).1 j

end Place

variable {E : Type} [Field E] [NumberField E] (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
  (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K}

include eq red unit ha pa sub in
/-- **Corollary 16.2, derivatives, values, first case**: `E_Δ` spans at most two dimensions. At every
contracting place of every nonzero algebraic `α`, for the Euler and for the ordinary derivatives. Uses:
none. -/
theorem jets_two_directions (hd : Bridge.dim P.support ≤ 2) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    JetConclusion K (index S a) N J (fun n j => powVal φ α (euler j (single hs θ b)) n) ∧
      JetConclusion K (index S a) N J (fun n j => powVal φ α (ordinary j (single hs θ b)) n) := by
  obtain ⟨u, hu⟩ := exists_labels hs sub
  refine jets_of_specialization hs θ b P num eq red unit a ha pa J N hu φ nz lt fun I _ n j _ => ?_
  have nzP (i : I) : eulerPolynomial S (j i).val P ≠ 0 := by
    intro h
    have h1 := constant_euler (S := S) (j i).val unit
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  refine (A1.atPlace hs (fun i => eulerPolynomial S (j i).val P) nzP
    (fun i => action_zero hs _) (fun i => ?_) ?_ v φ nz lt).1.1
  · choose w hw using fun l => jet_clear θ b P num eq J (j i) l
    rw [action_clear hs (jetList θ b J u n j i) (eulerPolynomial S (j i).val P)
      (fun l => PowerBasis.term (u (n i)) * w l) fun l => by
        rw [show jetList θ b J u n j i l =
            (PowerBasis.term (u (n i)) : RowRing S) * jetRows θ b J (j i) l from rfl,
          mul_left_comm, hw, MvPolynomial.coe_mul]]
    exact expressionAllowed hs _
  · have le : Width.diffSpace (fun i : I => eulerPolynomial S (j i).val P) ≤
        Submodule.span ℚ (Bridge.vec '' (P.support : Set (Expn S))) := by
      refine iSup_le fun i => ?_
      rw [Width.diffSpan, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [support_euler hs] at hx hy
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨y, hy, rfl⟩)
    exact (Submodule.finrank_mono le).trans hd

include eq red unit ha pa sub in
/-- **Corollary 16.2, derivatives, values, third case**: the trace of the support of `B` at some prime `p`
is finite (the hypothesis of Theorem 9.2). Uses: none. -/
theorem jets_thin {p : ℕ} (hp : p.Prime)
    (fin : (Thin.Final.trace (fun (_ : Unit) (_ : ({some θ} : Labels)) => b) p).Finite) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    JetConclusion K (index S a) N J (fun n j => powVal φ α (euler j (single hs θ b)) n) ∧
      JetConclusion K (index S a) N J (fun n j => powVal φ α (ordinary j (single hs θ b)) n) := by
  obtain ⟨u, hu⟩ := exists_labels hs sub
  refine jets_of_specialization hs θ b P num eq red unit a ha pa J N hu φ nz lt fun I _ n j hn => ?_
  have reg (i : I) (l) : RegularOperator S (jetList θ b J u n j i l) :=
    jet_regular θ b P num eq unit J (j i) l (n i)
  have hsupp : ∀ t ∈ Thin.Final.listSupport (jetList θ b J u n j),
      ∃ s ∈ Thin.Final.listSupport (fun (_ : Unit) (_ : ({some θ} : Labels)) => b),
        ∃ f ∈ Icc 1 N, t = s * f := by
    rintro t ⟨i, l, x, h, rfl⟩
    have h' : MvPowerSeries.coeff x
        ((PowerBasis.term (u (n i)) : RowRing S) * jetRows θ b J (j i) l) ≠ 0 := h
    rw [PowerBasis.term, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial_mul] at h'
    split_ifs at h' with hle
    · by_cases hl : l = jetLabel θ J (j i)
      · rw [hl, jet_at, coeffEulerRow, one_mul] at h'
        refine ⟨index S (x - u (n i)), ⟨(), ⟨some θ, Finset.mem_singleton_self _⟩, x - u (n i),
          right_ne_zero_of_mul h', rfl⟩, n i, hn i, ?_⟩
        calc index S x = index S (x - u (n i) + u (n i)) := by rw [tsub_add_cancel_of_le hle]
          _ = index S (x - u (n i)) * index S (u (n i)) := indexAdd _ _
          _ = index S (x - u (n i)) * n i := by rw [hu _ (hn i)]
      · rw [jet_off θ b J (j i) hl, map_zero, mul_zero] at h'
        exact absurd rfl h'
    · exact absurd rfl h'
  have finA : (Thin.Final.trace (jetList θ b J u n j) p).Finite :=
    fin.subset (Thin.Cons.trace_sub_of_mul hs
      (fun f hf => Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hf).1) hsupp p)
  exact Thin.Cons.rankAndIdeal_of_partA hs _ reg φ α _
    (Thin.Final.thin_ac_proved S hs _ I (jetList θ b J u n j) reg p hp finA E v φ α nz lt
      (values51 φ α fun i => action hs (jetList θ b J u n j i))
      (fun i => Thin.Final.values_exist hs (jetList θ b J u n j) reg φ lt i)).1

/-! ### Functions -/

/-- Polynomials of `K[z]` in `k((z))`. -/
theorem laurent_poly (k : Type) [Field k] [Algebra K k] (p : Polynomial K) :
    CoeffExtension.rationalLaurent (K := k) (Functional.polyMap (K := K) (L := k) p) =
      Functional.formalMap (K := K) (L := k) (p : PowerSeries K) := by
  have h := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := k) embed)
    (algebraMap (Polynomial K) (Disc.Regular embed) p)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Disc.series_poly,
    Functional.regularMap, IsLocalization.lift_eq] at h
  exact h.symm

/-- `(z^n)^j F^{(j)}(z^n) = ∑_{i ≤ j} s(j,i) (θ^i F)(z^n)`. -/
theorem function_ordinary (g : Series) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (((Polynomial.X : Polynomial K) ^ (n * j) : Polynomial K) : Series) * V n (ordinary j g) =
      ∑ i ∈ range (j + 1), ((Polynomial.C (stirling j i) : Polynomial K) : Series) * V n (euler i g) := by
  have e : ((PowerSeries.X : Series) ^ (n * j)) * V n (ordinary j g) =
      V n ((PowerSeries.X : Series) ^ j * ordinary j g) := by
    rw [Vexpand hn.ne', Vexpand hn.ne', map_mul, map_pow, PowerSeries.expand_X, pow_mul]
  rw [Polynomial.coe_pow, Polynomial.coe_X, e, ordinary_euler, Vexpand hn.ne', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← Vexpand hn.ne', Polynomial.coe_C, PowerSeries.smul_eq_C_mul]

include eq red unit ha pa sub in
/-- **Corollary 16.2, derivatives, functions**: the functions `(θ^j F_B)(z^n)`, and the functions
`F_B^{(j)}(z^n)`, over `k(z)`, for every extension `k` of `ℚ̄`. Uses: none. -/
theorem jets_functions (k : Type) [Field k] [Algebra K k] :
    letI : Algebra (Functional.Rat k) (LaurentSeries k) := CoeffExtension.rationalLaurent.toAlgebra
    JetConclusion (Functional.Rat k) (index S a) N J
        (fun n j => Functional.formalMap (K := K) (L := k) (V n (euler j (single hs θ b)))) ∧
      JetConclusion (Functional.Rat k) (index S a) N J
        (fun n j => Functional.formalMap (K := K) (L := k) (V n (ordinary j (single hs θ b)))) := by
  obtain ⟨u, hu⟩ := exists_labels hs sub
  let _ : Algebra (Functional.Rat k) (LaurentSeries k) := CoeffExtension.rationalLaurent.toAlgebra
  have first : JetConclusion (Functional.Rat k) (index S a) N J
      (fun n j => Functional.formalMap (K := K) (L := k) (V n (euler j (single hs θ b)))) := by
    refine jets_of_degrees hs θ b P num eq red unit a ha pa J N hu _ fun I _ n j hn => ?_
    obtain ⟨_, _, _, _, part⟩ := functionalRelations hs (fun i => action hs (jetList θ b J u n j i))
      (solutions hs _ fun i l => jet_regular θ b P num eq unit J (j i) l (n i))
    have h := (part k).1
    have e : (fun i => Functional.formalMap (K := K) (L := k) (action hs (jetList θ b J u n j i))) =
        fun i => Functional.formalMap (K := K) (L := k) (V (n i) (euler (j i).val (single hs θ b))) := by
      funext i
      rw [jetList, jet_dilate hs θ b J (j i) (hu _ (hn i))]
    rw [← e]
    exact h
  have inj : Function.Injective (Functional.polyMap (K := K) (L := k)) := by
    unfold Functional.polyMap
    exact (IsFractionRing.injective _ _).comp
      (Polynomial.map_injective (algebraMap K k) (algebraMap K k).injective)
  refine ⟨first, first.change (indexPos hs a)
    (fun n j => Functional.polyMap (K := K) (L := k) (Polynomial.X ^ (n * j)))
    (fun j i => Functional.polyMap (K := K) (L := k) (Polynomial.C (stirling j i)))
    (fun n j h => pow_ne_zero (n * j) Polynomial.X_ne_zero (inj (h.trans (map_zero _).symm)))
    (fun j => by rw [stirling_self, Polynomial.C_1, map_one]) fun n hn j => ?_⟩
  change CoeffExtension.rationalLaurent _ * _ = ∑ i ∈ _, CoeffExtension.rationalLaurent _ * _
  simp only [laurent_poly, ← map_mul, ← map_sum]
  rw [function_ordinary _ (mem_Icc.mp hn).1]

end Data

end CandidateI.Printed.FirstPowers
