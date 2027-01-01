import CandidateI.Printed.FirstPowersFunctions
import ArticleOne.I4BaseOperatorJets

/-!
# Corollary 16.2 (`firstpowers`), derivatives: the classes

Article I, Section 16 (`grids.tex`, lines 80 to 85): "If `B` has a single nonzero entry, at a seed
`Θ_{k,χ}`, then adjoining the Euler or the ordinary derivatives through order `J` at the same arguments
multiplies the transcendence degree by `J + 1`, and the entries with `D ∤ n` still form a transcendence
basis."

Here `b` is the nonzero entry, at the seed `Θ = some θ`, with reduced fraction `num / P`, `P(0) = 1`, so
that `Δ = P`. The symbol of `θ^j F_B` has the only entry `B^{[j]}`, with denominator `τ^j P`, at
`Θ_{k+j,χ}` (`jetRows`).

* `joint_independent`: the classes of `V_n θ^j F_B`, `D ∤ n ≤ N`, `j ≤ J`, are independent, because
  distinct orders occupy distinct seeds.
* `joint_rank`: all of them, `n ≤ N`, `j ≤ J`, have class rank `(J + 1)(N - ⌊N/D⌋)`.
* `independent_change`: a finite family generating the field of an independent family of the same length
  is independent.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S : Alphabet}

/-! ### The operator `X_p ↦ p^j X_p` -/

theorem coeff_euler (j : ℕ) (P : MvPolynomial S K) (a : Expn S) :
    (eulerPolynomial S j P).coeff a = (index S a : K) ^ j * P.coeff a := by
  rw [← MvPolynomial.coeff_coe, ← eulerPolynomial_coe, coeffEulerRow, MvPolynomial.coeff_coe]

theorem support_euler (hs : PrimeSet S) (j : ℕ) (P : MvPolynomial S K) :
    (eulerPolynomial S j P).support = P.support := by
  ext a
  have nz : (index S a : K) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs a).ne')
  rw [mem_support_iff, mem_support_iff, coeff_euler, mul_ne_zero_iff]
  exact and_iff_right nz

theorem constant_euler (j : ℕ) {P : MvPolynomial S K} (unit : constantCoeff P = 1) :
    constantCoeff (eulerPolynomial S j P) = 1 := by
  rw [constantCoeff_eq, coeff_euler, ← constantCoeff_eq, unit, mul_one]
  simp [index]

theorem coprime_euler (hs : PrimeSet S) (j : ℕ) {P Q : MvPolynomial S K} (red : IsRelPrime P Q) :
    IsRelPrime (eulerPolynomial S j P) (eulerPolynomial S j Q) := by
  have nz (p : S) : eulerWeight S j p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p p.property).ne_zero)
  let back : MvPolynomial S K →ₐ[K] MvPolynomial S K := aeval fun p => C (eulerWeight S j p)⁻¹ * X p
  have left : back.comp (eulerPolynomial S j) = AlgHom.id K _ := algHom_ext fun p => by
    simp only [back, AlgHom.comp_apply, aeval_X, map_mul, algHom_C, algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (nz p), C_1, one_mul]
  have right : (eulerPolynomial S j).comp back = AlgHom.id K _ := algHom_ext fun p => by
    simp only [back, AlgHom.comp_apply, aeval_X, map_mul, algHom_C, algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (nz p), C_1, one_mul]
  intro d h1 h2
  have e (R : MvPolynomial S K) : back (eulerPolynomial S j R) = R := DFunLike.congr_fun left R
  have h1' : back d ∣ P := by
    have := map_dvd back h1
    rwa [e] at this
  have h2' : back d ∣ Q := by
    have := map_dvd back h2
    rwa [e] at this
  have u := (red h1' h2').map (eulerPolynomial S j)
  rwa [show eulerPolynomial S j (back d) = d from DFunLike.congr_fun right d] at u

/-! ### The symbols of the derivatives -/

/-- The symbols `B^{[j]}`, `j ≤ J`, of the derivatives `θ^j F_B`, for `B` with the only entry `b` at the
seed `θ`. -/
def jetRows (θ : Label) (b : RowRing S) (J : ℕ) (j : Fin (J + 1)) :
    transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val) → RowRing S :=
  transformedRows (fun (_ : Fin (J + 1)) (_ : ({some θ} : Labels)) => b) (fun j => j.val) j

/-- The seed of `θ^j F_B`. -/
def jetLabel (θ : Label) (J : ℕ) (j : Fin (J + 1)) :
    transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val) :=
  labelEmbedding ({some θ} : Labels) (fun j : Fin (J + 1) => j.val) j
    ⟨some θ, Finset.mem_singleton_self _⟩

/-- The function `F_B`. -/
def single (hs : PrimeSet S) (θ : Label) (b : RowRing S) : Series :=
  action hs fun _ : ({some θ} : Labels) => b

theorem jet_action (hs : PrimeSet S) (θ : Label) (b : RowRing S) (J : ℕ) (j : Fin (J + 1)) :
    action hs (jetRows θ b J j) = euler j.val (single hs θ b) :=
  (actionEuler hs (fun (_ : Fin (J + 1)) (_ : ({some θ} : Labels)) => b) (fun j => j.val) j).symm

theorem jet_at (θ : Label) (b : RowRing S) (J : ℕ) (j : Fin (J + 1)) :
    jetRows θ b J j (jetLabel θ J j) = eulerRow S j.val b :=
  transformedRows_at (fun (_ : Fin (J + 1)) (_ : ({some θ} : Labels)) => b) (fun j => j.val) j _

theorem jet_off (θ : Label) (b : RowRing S) (J : ℕ) (j : Fin (J + 1))
    {l : transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val)}
    (h : l ≠ jetLabel θ J j) : jetRows θ b J j l = 0 := by
  unfold jetRows transformedRows
  refine dite_eq_right ?_
  rintro ⟨k, e⟩
  refine h (e.symm.trans (congrArg _ (Subtype.ext ?_)))
  exact Finset.mem_singleton.mp k.property

theorem jet_injective (θ : Label) (J : ℕ) : Function.Injective (jetLabel θ J) := by
  intro i j e
  have h : eulerLabel i.val (some θ) = eulerLabel j.val (some θ) := congrArg Subtype.val e
  have h' : θ.weight + i.val = θ.weight + j.val := congrArg Label.weight (Option.some.inj h)
  exact Fin.ext (Nat.add_left_cancel h')

section Data

variable (hs : PrimeSet S) (θ : Label) (b : RowRing S) (P num : MvPolynomial S K)
  (eq : (P : RowRing S) * b = num) (red : IsRelPrime P num) (unit : constantCoeff P = 1)
  (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (J N : ℕ)
  {u : ℕ → Expn S} (hu : ∀ n ∈ Icc 1 N, index S (u n) = n)

/-- Denominators of `B^{[j]}`. -/
def jetDen (θ : Label) (P : MvPolynomial S K) (J : ℕ) (j : Fin (J + 1))
    (l : transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val)) : MvPolynomial S K :=
  if l = jetLabel θ J j then eulerPolynomial S j.val P else 1

/-- Numerators of `B^{[j]}`. -/
def jetNum (θ : Label) (num : MvPolynomial S K) (J : ℕ) (j : Fin (J + 1))
    (l : transformedLabels ({some θ} : Labels) (fun j : Fin (J + 1) => j.val)) : MvPolynomial S K :=
  if l = jetLabel θ J j then eulerPolynomial S j.val num else 0

include eq in
theorem jet_eq (j : Fin (J + 1)) (l) :
    (jetDen θ P J j l : RowRing S) * jetRows θ b J j l = jetNum θ num J j l := by
  unfold jetDen jetNum
  by_cases h : l = jetLabel θ J j
  · rw [ite_eq_left h, ite_eq_left h, h, jet_at, ← eulerPolynomial_coe, ← eulerPolynomial_coe,
      ← map_mul, eq]
  · rw [ite_eq_right h, ite_eq_right h, jet_off θ b J j h, mul_zero, MvPolynomial.coe_zero]

include hs red in
theorem jet_red (j : Fin (J + 1)) (l) : IsRelPrime (jetDen θ P J j l) (jetNum θ num J j l) := by
  unfold jetDen jetNum
  by_cases h : l = jetLabel θ J j
  · rw [ite_eq_left h, ite_eq_left h]
    exact coprime_euler hs _ red
  · rw [ite_eq_right h, ite_eq_right h]
    exact isRelPrime_one_left

theorem jet_lcm (j : Fin (J + 1)) (R : MvPolynomial S K) :
    (∀ l, jetDen θ P J j l ∣ R) ↔ eulerPolynomial S j.val P ∣ R := by
  constructor
  · intro h
    have := h (jetLabel θ J j)
    rwa [jetDen, ite_eq_left rfl] at this
  · intro h l
    unfold jetDen
    split_ifs
    · exact h
    · exact one_dvd _

include eq unit in
theorem jet_regular (j : Fin (J + 1)) (l) (n : ℕ) :
    RegularOperator S (PowerBasis.shift (jetRows θ b J j) u n l) := by
  obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (jet_eq θ b P num eq J j l)
    ((jet_lcm θ P J j _).mpr dvd_rfl l)
  exact ⟨PowerBasis.term (u n) * w, eulerPolynomial S j.val P, constant_euler _ unit, by
    rw [show PowerBasis.shift (jetRows θ b J j) u n l =
        (PowerBasis.term (u n) : RowRing S) * jetRows θ b J j l from rfl,
      mul_left_comm, hw, MvPolynomial.coe_mul]⟩

include eq red unit ha pa hu

/-- The classes of `V_n θ^j F_B`, `D ∤ n ≤ N`, for one order `j`. -/
theorem order_independent (j : Fin (J + 1)) : LinearIndependent K
    (cl ∘ fun n : ↥(BetaI.FirstPowers.kept N (index S a)) =>
      action hs (PowerBasis.shift (jetRows θ b J j) u n.val)) :=
  kept_independent hs (jetRows θ b J j) (jetDen θ P J j) (jetNum θ num J j) (jet_eq θ b P num eq J j)
    (jet_red hs θ P num red J j) (eulerPolynomial S j.val P) (jet_lcm θ P J j) (constant_euler _ unit) a
    (by rwa [support_euler hs]) (by rwa [support_euler hs]) N hu

theorem order_rank (j : Fin (J + 1)) :
    ArticleI.classRank (fun n : ↥(Icc 1 N) => action hs (PowerBasis.shift (jetRows θ b J j) u n)) =
      N - N / index S a :=
  PowerBasis.count hs (jetRows θ b J j) (jetDen θ P J j) (jetNum θ num J j) (jet_eq θ b P num eq J j)
    (jet_red hs θ P num red J j) (eulerPolynomial S j.val P) (jet_lcm θ P J j) (constant_euler _ unit) a
    (by rwa [support_euler hs]) (by rwa [support_euler hs]) N u hu

/-- The classes of `V_n θ^j F_B`, `D ∤ n ≤ N`, `j ≤ J`, are independent: distinct orders occupy distinct
seeds. -/
theorem joint_independent : LinearIndependent K
    (cl ∘ fun t : ↥(BetaI.FirstPowers.kept N (index S a)) × Fin (J + 1) =>
      action hs (PowerBasis.shift (jetRows θ b J t.2) u t.1.val)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨n₀, j₀⟩
  have mem : ∑ t : ↥(BetaI.FirstPowers.kept N (index S a)) × Fin (J + 1),
      c t • action hs (PowerBasis.shift (jetRows θ b J t.2) u t.1.val) ∈ rational := by
    refine (Submodule.Quotient.mk_eq_zero rational).mp ?_
    change cl _ = 0
    rw [map_sum]
    simpa only [map_smul, Function.comp_apply] using hc
  have crit := (actionCriterion hs
    (fun t : ↥(BetaI.FirstPowers.kept N (index S a)) × Fin (J + 1) =>
      PowerBasis.shift (jetRows θ b J t.2) u t.1.val)
    (fun t l => jet_regular θ b P num eq unit J t.2 l t.1.val) c).mp mem
  have one : ∑ n : ↥(BetaI.FirstPowers.kept N (index S a)),
      c (n, j₀) • action hs (PowerBasis.shift (jetRows θ b J j₀) u n.val) ∈ rational := by
    refine (actionCriterion hs
      (fun n : ↥(BetaI.FirstPowers.kept N (index S a)) => PowerBasis.shift (jetRows θ b J j₀) u n.val)
      (fun n l => jet_regular θ b P num eq unit J j₀ l n.val) fun n => c (n, j₀)).mpr fun l => ?_
    by_cases h : l = jetLabel θ J j₀
    · have h' := crit l
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j₀] at h'
      · exact h'
      · intro j _ hj
        refine Finset.sum_eq_zero fun n _ => ?_
        have off : l ≠ jetLabel θ J j := fun e => hj (jet_injective θ J (e.symm.trans h))
        rw [PowerBasis.shift, jet_off θ b J j off, mul_zero, smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have zero (n : ↥(BetaI.FirstPowers.kept N (index S a))) :
          PowerBasis.shift (jetRows θ b J j₀) u n.val l = 0 := by
        rw [PowerBasis.shift, jet_off θ b J j₀ h, mul_zero]
      simp only [zero, smul_zero, Finset.sum_const_zero]
      exact Submodule.zero_mem _
  have e := (Submodule.Quotient.mk_eq_zero rational).mpr one
  change cl _ = 0 at e
  rw [map_sum] at e
  exact Fintype.linearIndependent_iff.mp (order_independent hs θ b P num eq red unit a ha pa J N hu j₀)
    (fun n => c (n, j₀)) (by simpa only [map_smul, Function.comp_apply] using e) n₀

/-- The class rank of all `V_n θ^j F_B`, `n ≤ N`, `j ≤ J`. -/
theorem joint_rank : ArticleI.classRank (fun t : ↥(Icc 1 N) × Fin (J + 1) =>
    action hs (PowerBasis.shift (jetRows θ b J t.2) u t.1.val)) =
      (J + 1) * (N - N / index S a) := by
  have hD := indexPos hs a
  let T := BetaI.FirstPowers.kept N (index S a)
  have hT (n : ℕ) (h : n ∈ T) : n ∈ Icc 1 N := (Finset.mem_sdiff.mp h).1
  let g : ℕ → Fin (J + 1) → Series := fun n j => action hs (PowerBasis.shift (jetRows θ b J j) u n)
  let W := Submodule.span K (Set.range (cl ∘ fun t : ↥T × Fin (J + 1) => g t.1.val t.2))
  have order (j : Fin (J + 1)) (n : ↥(Icc 1 N)) : cl (g n.val j) ∈ W := by
    let A := Submodule.span K (Set.range (cl ∘ fun n : ↥T => g n.val j))
    let B := Submodule.span K (Set.range (cl ∘ fun n : ↥(Icc 1 N) => g n.val j))
    have fin : FiniteDimensional K B := FiniteDimensional.span_of_finite K (Set.finite_range _)
    have le : A ≤ B := Submodule.span_mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨n.val, hT n.val n.2⟩, rfl⟩)
    have dimA : Module.finrank K A = N - N / index S a := by
      rw [finrank_span_eq_card (order_independent hs θ b P num eq red unit a ha pa J N hu j),
        Fintype.card_coe, BetaI.FirstPowers.card_kept _ _ hD]
    have dimB : Module.finrank K B = N - N / index S a :=
      order_rank hs θ b P num eq red unit a ha pa J N hu j
    have same : A = B := Submodule.eq_of_le_of_finrank_eq le (dimA.trans dimB.symm)
    have mem : cl (g n.val j) ∈ A := by
      rw [same]
      exact Submodule.subset_span ⟨n, rfl⟩
    refine Submodule.span_mono ?_ mem
    rintro _ ⟨n, rfl⟩
    exact ⟨(n, j), rfl⟩
  have whole : Submodule.span K (Set.range (cl ∘ fun t : ↥(Icc 1 N) × Fin (J + 1) => g t.1.val t.2)) =
      W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact order t.2 t.1
    · refine Submodule.span_mono ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨(⟨t.1.val, hT t.1.val t.1.2⟩, t.2), rfl⟩
  change Module.finrank K
    (Submodule.span K (Set.range (cl ∘ fun t : ↥(Icc 1 N) × Fin (J + 1) => g t.1.val t.2))) = _
  rw [whole, finrank_span_eq_card (joint_independent hs θ b P num eq red unit a ha pa J N hu),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, BetaI.FirstPowers.card_kept _ _ hD, mul_comm]

end Data

/-! ### Independence from the degree -/

/-- Generators of a field, not more than its transcendence degree, are algebraically independent. -/
theorem independent_of_top {F M ι : Type} [Field F] [Field M] [Algebra F M] [Finite ι] {z : ι → M}
    (top : IntermediateField.adjoin F (Set.range z) = ⊤) (h : Cardinal.mk ι ≤ Algebra.trdeg F M) :
    AlgebraicIndependent F z := by
  have alg : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range z)) M := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin F (Set.range z) := by
      rw [top]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin F (Set.range z))
  have alg' : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range z)) M :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp alg
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F z h).1

/-- Algebraic independence in an intermediate field and in the large field. -/
theorem independent_val {F E ι : Type} [Field F] [Field E] [Algebra F E] {M : IntermediateField F E}
    {y : ι → M} (h : AlgebraicIndependent F y) : AlgebraicIndependent F (fun i => (y i : E)) :=
  h.map' (f := M.val) M.val.injective

/-- An algebraically independent family in an intermediate field bounds its transcendence degree. -/
theorem card_le_degree {F E ι : Type} [Field F] [Field E] [Algebra F E] (M : IntermediateField F E)
    {y : ι → E} (mem : ∀ i, y i ∈ M) (hy : AlgebraicIndependent F y) :
    Cardinal.mk ι ≤ Algebra.trdeg F M := by
  have h : AlgebraicIndependent F (M.val ∘ fun i => (⟨y i, mem i⟩ : M)) := hy
  exact (AlgebraicIndependent.of_comp M.val h).cardinalMk_le_trdeg

/-- The generators of an embedded field generate it. -/
theorem embedding_top {F E L ι : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    (f : L →ₐ[F] E) (w : ι → L) (gen : f.fieldRange ≤ IntermediateField.adjoin F (Set.range (f ∘ w))) :
    IntermediateField.adjoin F (Set.range w) = ⊤ := by
  apply IntermediateField.map_injective f
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, ← Set.range_comp]
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) gen
  rintro _ ⟨i, rfl⟩
  exact ⟨w i, rfl⟩

/-- Independence from the degree, for a field embedded in `E`. -/
theorem independent_of_embedding {F E L ι : Type} [Field F] [Field E] [Field L] [Algebra F E]
    [Algebra F L] [Finite ι] (f : L →ₐ[F] E) (w : ι → L)
    (gen : f.fieldRange ≤ IntermediateField.adjoin F (Set.range (f ∘ w)))
    (h : Cardinal.mk ι ≤ Algebra.trdeg F L) : AlgebraicIndependent F (f ∘ w) :=
  (independent_of_top (embedding_top f w gen) h).map' f.injective

/-- A finite family whose field has transcendence degree at least its length is algebraically
independent. -/
theorem independent_of_degree {F E ι : Type} [Field F] [Field E] [Algebra F E] [Finite ι]
    {M : IntermediateField F E} {z : ι → E} (mem : ∀ i, z i ∈ M)
    (gen : IntermediateField.adjoin F (Set.range z) = M) (h : Cardinal.mk ι ≤ Algebra.trdeg F M) :
    AlgebraicIndependent F z := by
  have g : M.val.fieldRange ≤
      IntermediateField.adjoin F (Set.range (M.val ∘ fun i => (⟨z i, mem i⟩ : M))) := by
    rw [IntermediateField.fieldRange_val]
    exact gen.ge
  exact independent_of_embedding M.val (fun i => (⟨z i, mem i⟩ : M)) g h

/-- A finite family which generates the field of an algebraically independent family of the same length is
algebraically independent. -/
theorem independent_change {F E ι : Type} [Field F] [Field E] [Algebra F E] [Finite ι] {y z : ι → E}
    (hy : AlgebraicIndependent F y)
    (h : IntermediateField.adjoin F (Set.range z) = IntermediateField.adjoin F (Set.range y)) :
    AlgebraicIndependent F z := by
  refine independent_of_degree (fun i => ?_) h (card_le_degree _
    (fun i => IntermediateField.subset_adjoin F _ (Set.mem_range_self i)) hy)
  rw [← h]
  exact IntermediateField.subset_adjoin F _ (Set.mem_range_self i)

end CandidateI.Printed.FirstPowers
