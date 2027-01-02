import CandidateI.Directions
import ArticleOne.Run102Lift

/-!
# Corollaries `liftdegree` and `homlift` of Article I under the new Theorem A(1)

The stable proofs (`Port103.lift`, `Port103.homogeneous`) supply Theorem A
through `I4Base.OpeningTheorem` and the marked points; their closures reach
Matveev's bound and the subspace theorem. Here the specialization of the basis
sublist comes from the new Theorem A(1) (`CandidateI.A1.complex`), whose
closure reaches neither. The presentation (basis sublist `g`, matrix `M`,
rational remainders `r`) is chosen once for the family, before the point, as
in the printed corollary (`I4Base.uniformLifting`).

* `TwoDirections f`: the hypothesis of Theorem A(1) on a family, in one
  alphabet (`twoDirections_of_varying` reduces the printed form, one alphabet
  per function, to it); it passes to subfamilies (`TwoDirections.comp`).
* `liftdegree`: Corollary `liftdegree` in case A(1): for every `α` with
  `0 < |α| < 1`, every nonzero `P` vanishing at `f(α)` lifts to
  `P(X + r(α) - r(z))`, which vanishes at `f(z)`, specializes to `P` at `α`,
  and has the same total degree and highest homogeneous part.
* `homogeneousOfLifts`: the stable proof of Corollary `homlift`
  (`I4Base.Run102.homogeneousLifting`) from any presentation that lifts at `α`;
  `homlift`: Corollary `homlift` in case A(1).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Base.Run102
open scoped Classical Polynomial

namespace CandidateI.Lifts
noncomputable section

variable {I : Type} [Fintype I]

/-- The hypothesis of Theorem A(1) for a family, written in one alphabet: each
`fᵢ` is a normalized solution of `Pᵢ(V) fᵢ = Rᵢ` with an admissible right-hand
side, and the exponent differences of the `Pᵢ` span at most two dimensions. -/
def TwoDirections (f : I → Series) : Prop :=
  ∃ S : Alphabet, PrimeSet S ∧ ∃ P : I → MvPolynomial S K, (∀ i, P i ≠ 0) ∧
    (∀ i, PowerSeries.constantCoeff (f i) = 0) ∧
    (∀ i, AllowedRHS (applyOp S (P i) (f i))) ∧
    Module.finrank ℚ (Width.diffSpace P) ≤ 2

/-- The printed form of the hypothesis (one alphabet `Sᵢ` per function, exponent
differences read in `ℚ^S`, `S = ⋃ Sᵢ`) implies `TwoDirections`. -/
theorem twoDirections_of_varying {f : I → Series} (A : I → Alphabet)
    (hs : ∀ i, PrimeSet (A i)) (P : ∀ i, MvPolynomial (A i) K) (hP : ∀ i, P i ≠ 0)
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp (A i) (P i) (f i)))
    (hd : Module.finrank ℚ (Width.diffSpace fun i =>
      widen (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)) (P i)) ≤ 2) :
    TwoDirections f := by
  have hS : PrimeSet (Finset.univ.biUnion A) := fun p hp => by
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hp
    exact hs i p h
  refine ⟨_, hS, fun i => widen (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)) (P i),
    fun i => widenNe _ (hP i), hz, fun i => ?_, hd⟩
  rw [widenAction (hs i) hS _ _ (hz i)]
  exact hr i

omit [Fintype I] in
/-- The hypothesis passes to subfamilies. -/
theorem TwoDirections.comp {f : I → Series} {J : Type} (a : J → I) (h : TwoDirections f) :
    TwoDirections (f ∘ a) := by
  obtain ⟨S, hs, P, hP, hz, hr, hd⟩ := h
  refine ⟨S, hs, P ∘ a, fun j => hP (a j), fun j => hz (a j), fun j => hr (a j), ?_⟩
  refine le_trans (Submodule.finrank_mono ?_) hd
  exact iSup_le fun j => le_iSup (fun i => Width.diffSpan (P i)) (a j)

/-- Under `TwoDirections`, every point of the disc specializes the family
(new Theorem A(1), complex embedding). -/
theorem specializes {f : I → Series} (h : TwoDirections f) {α : K} (hx : InDisc α) :
    Specializes f α := by
  obtain ⟨S, hs, P, hP, hz, hr, hd⟩ := h
  exact (A1.complex hs P hP hz hr hd hx).1

/-- **Corollary `liftdegree` of Article I in case A(1).** One presentation of the
family, chosen before the point, lifts every relation at every `α` with
`0 < |α| < 1` when the family satisfies the hypothesis of Theorem A(1). -/
theorem liftdegree (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), TwoDirections f → B.LiftsAt a ha := by
  have conv (i : I) : Converges (f i) := by
    obtain ⟨S, sol⟩ := hf i
    exact converges sol
  obtain ⟨J, inst, B, h⟩ := uniformLifting f conv
  exact ⟨J, inst, B, fun a ha two => h a ha (specializes (two.comp B.a) ha)⟩

/-- The proof of the stable `I4Base.Run102.homogeneousLifting` (Corollary
`homlift`), from any presentation that lifts at `a`. -/
theorem homogeneousOfLifts (f : I → Series) {J : Type} [Fintype J]
    (B : Disc.Presentation embed rational f J)
    (a : K) (ha : InDisc a) (lifts : B.LiftsAt a ha)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  obtain ⟨D,n,clear⟩ := Disc.commonDenominator embed B.r
  let π := Disc.point embed a ha.2
  let ι := algebraMap K[X] (Disc.Regular embed)
  let lam : K := (D : K[X]).eval a
  have lamnz : lam ≠ 0 := by
    intro z
    apply D.property (embed a) ha.2
    rw [Polynomial.eval₂_at_apply, show (D : K[X]).eval a = 0 from z, map_zero]
  let T : I → K[X] := fun i => (D : K[X]) * Polynomial.C (π (B.r i)) - n i
  let g : Option I → MvPolynomial (Option I) K[X] := fun j =>
    j.elim (C (D : K[X]) * X none) (fun i => C (D : K[X]) * X (some i) + C (T i) * X none)
  let κ : K →+* MvPolynomial (Option I) K[X] := C.comp Polynomial.C
  refine ⟨C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P, ?_, ?_, ?_⟩
  · have hg : ∀ j, (g j).IsHomogeneous 1 := by
      rintro (_ | i)
      · exact isHomogeneous_C_mul_X _ _
      · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
    have h := hom.eval₂ κ g (fun r => isHomogeneous_C _ _) hg
    rw [one_mul] at h
    exact h.C_mul _
  · -- the specialization at `a`
    let μ := MvPolynomial.map (σ := Option I) (Polynomial.evalRingHom a)
    have clearAt (i : I) : (n i).eval a = lam * π (B.r i) := by
      have h := congrArg π (clear i)
      rw [map_mul] at h
      change π (ι (D : K[X])) * π (B.r i) = π (ι (n i)) at h
      rw [Disc.point_poly, Disc.point_poly] at h
      exact h.symm
    have coeffs : μ.comp κ = C := by
      ext r
      simp [μ, κ]
    have vars : μ ∘ g = fun j => C lam * X j := by
      funext j
      cases j with
      | none => simp [μ, g, lam]
      | some i =>
        simp only [Function.comp_apply, g, Option.elim_some, μ, map_add, map_mul, map_C, map_X,
          Polynomial.coe_evalRingHom]
        rw [show Polynomial.eval a (T i) = 0 by
          simp only [T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, clearAt]
          ring]
        simp [lam]
    change μ (C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P) = P
    rw [map_mul, eval₂_comp_left, coeffs, vars, eval₂_scale hom, eval₂_eta]
    simp only [μ, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ lamnz, one_pow, map_one,
      one_mul]
  · -- the vanishing at `z`
    let ψ : K[X] →+* Series := (Polynomial.coeToPowerSeries.algHom (R := K) K).toRingHom
    let σ := (Disc.series embed).toRingHom
    have σι : σ.comp ι = ψ := RingHom.ext fun p => by
      change Disc.series embed (algebraMap K[X] (Disc.Regular embed) p) =
        Polynomial.coeToPowerSeries.algHom K p
      rw [Disc.series_poly, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
        PowerSeries.map_id, id_eq]
    let ρ : K →+* Series := ψ.comp Polynomial.C
    have σconst : σ.comp (algebraMap K (Disc.Regular embed)) = ρ := by
      rw [show algebraMap K (Disc.Regular embed) = ι.comp Polynomial.C from
        (IsScalarTower.algebraMap_eq K K[X] (Disc.Regular embed))]
      rw [← RingHom.comp_assoc, σι]
    let shift : I → Disc.Regular embed :=
      fun i => algebraMap K (Disc.Regular embed) (π (B.r i)) - B.r i
    let u : I → Series := fun i => f i + σ (shift i)
    have nσ (i : I) : ψ (n i) = ψ (D : K[X]) * σ (B.r i) := by
      have h := congrArg σ (clear i)
      rw [map_mul] at h
      rw [← σι] at *
      exact h.symm
    let k := eval₂Hom ψ (fun j => j.elim 1 f : Option I → Series)
    have kcoeffs : k.comp κ = ρ := by
      ext r
      simp [k, κ, ρ]
    have kvars : k ∘ g = fun j => ψ (D : K[X]) * j.elim 1 u := by
      funext j
      cases j with
      | none => simp [k, g]
      | some i =>
        simp only [Function.comp_apply, g, Option.elim_some, k, map_add, map_mul, eval₂Hom_C,
          eval₂Hom_X', Option.elim_none, mul_one, u]
        simp only [T, map_sub, map_mul, nσ, shift]
        rw [show ψ (Polynomial.C (π (B.r i))) =
            σ (algebraMap K (Disc.Regular embed) (π (B.r i))) from
          (congrArg (fun h : K →+* Series => h (π (B.r i))) σconst).symm]
        ring
    -- the dehomogenized relation and its lift
    let p := dehomogenize P
    have pval : eval₂ ρ u p = eval₂ ρ (fun j => j.elim 1 u) P := by
      let k' := eval₂Hom ρ u
      change k' (eval₂ C (fun j => j.elim 1 X) P) = _
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp [k']
      · funext j; cases j <;> simp [k']
    have lifted : eval₂ ρ u p = 0 := by
      by_cases pz : p = 0
      · rw [pz, eval₂_zero]
      have prel : eval₂Hom embed (fun i => Disc.value embed (f i) (embed a)) p = 0 := by
        change eval₂Hom embed _ (eval₂ C (fun j => j.elim 1 X) P) = 0
        rw [eval₂_comp_left, ← rel, coe_eval₂Hom]
        congr 1
        · ext r; simp
        · funext j; cases j <;> simp
      obtain ⟨_,_,_,zero⟩ := lifts p pz prel
      rw [aeval_def, eval₂_comp_left, coe_eval₂Hom] at zero
      rw [← zero]
      congr 1
      · refine RingHom.ext fun r => ?_
        change ρ r = (eval₂Hom (Disc.series embed).toRingHom f)
          (algebraMap K (MvPolynomial I (Disc.Regular embed)) r)
        rw [MvPolynomial.algebraMap_apply, eval₂Hom_C, ← σconst]
        rfl
      · funext i
        simp [u, shift, σ, π]
    change k (C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P) = 0
    rw [map_mul, eval₂_comp_left, kcoeffs, kvars, eval₂_scale hom, ← pval, lifted,
      mul_zero, mul_zero]

/-- **Corollary `homlift` of Article I in case A(1).** Let `f₀ = 1` and let the
family `f₁, …, f_t` satisfy the hypothesis of Theorem A(1), and `0 < |α| < 1`.
Every nonzero homogeneous `P` of degree `d` with `P(1, f(α)) = 0` has a lift
`Q ∈ K[z][X₀, …, X_t]`, homogeneous of degree `d`, with `Q(z, 1, f(z)) = 0` and
`Q(α, X) = P`. -/
theorem homlift (f : I → Series) (two : TwoDirections f)
    (a : K) (ha : InDisc a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  have hf (i : I) : ∃ S, SolutionOn S (f i) := by
    obtain ⟨S, hs, Q, hQ, hz, hr, -⟩ := two
    exact ⟨S, hs, hz i, Q i, hQ i, hr i⟩
  obtain ⟨J, inst, B, h⟩ := liftdegree f hf
  let _ : Fintype J := inst
  exact homogeneousOfLifts f B a ha (h a ha two) P d hom rel

/-- **Interface (case of Theorem `thin`).** Every finite sublist of `f`
specializes at `α`: the conclusion of Theorem `thin` for the sublists, which the
printed proof obtains from Theorem `thin` and Lemma `thininv` (the trace depends
only on the span of the classes). Not proved here. -/
def SublistsSpecialize (f : I → Series) (α : K) : Prop :=
  ∀ (J : Type) [Fintype J] (b : J → I), Specializes (f ∘ b) α

/-- **Corollary `liftdegree`, case of Theorem `thin`, conditional** on
`SublistsSpecialize f α` at the points considered: one presentation, chosen before
the point, lifts every relation at every such `α`. -/
theorem liftdegree_of_sublists (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), SublistsSpecialize f a → B.LiftsAt a ha := by
  have conv (i : I) : Converges (f i) := by
    obtain ⟨S, sol⟩ := hf i
    exact converges sol
  obtain ⟨J, inst, B, h⟩ := uniformLifting f conv
  exact ⟨J, inst, B, fun a ha spec => h a ha (@spec J inst B.a)⟩

/-- **Corollary `homlift`, case of Theorem `thin`, conditional** on
`SublistsSpecialize f α`. -/
theorem homlift_of_sublists (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a) (spec : SublistsSpecialize f a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  obtain ⟨J, inst, B, h⟩ := liftdegree_of_sublists f hf
  let _ : Fintype J := inst
  exact homogeneousOfLifts f B a ha (h a ha spec) P d hom rel

omit [Fintype I] in
/-- Under `TwoDirections`, the interface holds (new Theorem A(1) for each sublist). -/
theorem sublistsSpecialize_of_two {f : I → Series} (two : TwoDirections f) {α : K}
    (hx : InDisc α) : SublistsSpecialize f α :=
  fun _ _ b => specializes (two.comp b) hx

end
end CandidateI.Lifts
