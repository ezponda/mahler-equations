import ArticleOne.I4BaseSeedBoxFormalOrdinary
import ArticleOne.I4BaseFaceFunctional
import trust.CutLib

/-!
# Corollary 16.4, the functions: a proof without external input

`rectangle_functions` has the statement of `I4Base.SeedBox.ordinaryFunctional` (checked below by `rfl`): the functions of
Corollary 16.4 and their ordinary derivatives of order less than `m`, over `L(z)` for every field `L` that contains
the algebraic numbers: independence of the rim functions, the field that they generate, its transcendence
degree and the ideal of relations.

The proof of `ordinaryFunctional` takes the independence of the rim functions from the values at the points
`1/b` (`functionIndependentReciprocal`), and these from the imported subspace theorem. Here the independence
comes from the functional argument, `I4Base.PrintedFace.functionEval_injective` (the independence of solutions with
independent classes, the one used for Theorem 2.1 (a) through `I4Base.functionalRelations`), applied to the classes of
`I4Base.SeedBox.boundaryClasses`. Uses: none.

Copied text: `jets_functional` is `I4Base.SeedBox.jetsFunctional` (`ArticleOne/I4BaseSeedBoxFunctions.lean`) with that single
change; the private lemmas of the sections below and the proof of `rectangle_functions` are those of
`ArticleOne/I4BaseSeedBoxFormalOrdinary.lean`, which are private there. The check at the end fails unless the closure is
free of the imported development; it also verifies that the old theorem does reach it.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.Printed
open I4Base I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical Polynomial
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {h : Option Label} {f : Series}

/-- The normalized Euler jets: independence of the rim, generators, transcendence degree and relations.
Copy of `I4Base.SeedBox.jetsFunctional` with the functional argument for the independence. Uses: none. -/
theorem jets_functional (hs : PrimeSet S) (sn : S.Nonempty) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) :
    ∃ r : Grid N × Fin m → Disc.Regular embed,
      (∀ i, Disc.series embed (r i) = rhs h N m i) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        letI : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
        let y := fun i => Functional.formalMap (K := K) (L := L) (jets N f m i)
        let w := fun (j : Fin m) (p : S) => Functional.constMap (L := L) (jetWeight S j.val p)
        let b := fun i => Functional.regularMap (L := L) embed (r i)
        AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) ∧
          IntermediateField.adjoin (Functional.Rat L) (Set.range y) =
            IntermediateField.adjoin (Functional.Rat L) (Set.range (y ∘ rimInclusion)) ∧
          Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range y)) =
            (boxSize N m : Cardinal) ∧
          RingHom.ker (aeval y).toRingHom = jetRows w b := by
  choose r hr using fun i : Grid N × Fin m => rhsInLocalization (h := h) hs i
  refine ⟨r,hr,?_⟩
  intro L field alg
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let y := fun i => Functional.formalMap (K := K) (L := L) (jets N f m i)
  have ind : Function.Injective (functionEval (jets N f m ∘ rimInclusion)) :=
    PrintedFace.functionEval_injective hs
      (fun i => jetSolutions hs eq (rimInclusion i)) (boundaryClasses hs sn eq N m)
  have ai0 : AlgebraicIndependent K[X] (jets N f m ∘ rimInclusion) :=
    (algebraicIndependent_iff_injective_aeval).mpr ind
  have ai : AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) :=
    CoeffExtension.extendRational _ ai0
  refine ⟨ai,eliminateJetRows _ _ y ?_ ai⟩
  intro a d j
  change Functional.formalMap (K := K) (L := L) (jets N f m (a,j)) = _
  rw [jetRecurrence hs eq a d j,map_add,map_sum]
  have read := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed) (r (a,j))
  change Functional.formalMap (K := K) (L := L) (Disc.series embed (r (a,j))) =
    CoeffExtension.rationalLaurent (Functional.regularMap (L := L) embed (r (a,j))) at read
  rw [hr] at read
  change Functional.formalMap (K := K) (L := L) (rhs h N m (a,j)) = _ at read
  change Functional.formalMap (K := K) (L := L) (rhs h N m (a,j)) + _ = _
  rw [read]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Algebra.smul_def,map_mul,formalScalar]
  rfl

section ScalarExtension
variable {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra F E]
variable {J : Type}

private def extendedSubstitution (e : MvPolynomial J K →ₐ[K] MvPolynomial J K) :
    MvPolynomial J F →ₐ[F] MvPolynomial J F :=
  aeval fun i => MvPolynomial.map (algebraMap K F) (e (X i))

private theorem extendedSubstitution_map (e : MvPolynomial J K →ₐ[K] MvPolynomial J K)
    (P : MvPolynomial J K) :
    extendedSubstitution (F := F) e (MvPolynomial.map (algebraMap K F) P) =
      MvPolynomial.map (algebraMap K F) (e P) := by
  have eq : ((extendedSubstitution (F := F) e).toRingHom).comp
      (MvPolynomial.map (algebraMap K F)) =
        (MvPolynomial.map (algebraMap K F)).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change extendedSubstitution e (MvPolynomial.map (algebraMap K F) (C k)) =
        MvPolynomial.map (algebraMap K F) (e (C k))
      have ec : e (C k) = C k := e.commutes k
      rw [ec]
      simp only [map_C,extendedSubstitution,aeval_C,algebraMap_eq]
    · intro i
      change extendedSubstitution e (MvPolynomial.map (algebraMap K F) (X i)) =
        MvPolynomial.map (algebraMap K F) (e (X i))
      simp only [map_X,extendedSubstitution,aeval_X]
  exact RingHom.congr_fun eq P

private def extendedEquiv (e : MvPolynomial J K ≃ₐ[K] MvPolynomial J K) :
    MvPolynomial J F ≃ₐ[F] MvPolynomial J F := by
  apply AlgEquiv.ofAlgHom (extendedSubstitution e.toAlgHom) (extendedSubstitution e.symm.toAlgHom)
  · apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,AlgHom.id_apply]
    change extendedSubstitution (F := F) e.toAlgHom
      (aeval (fun j => MvPolynomial.map (algebraMap K F) (e.symm (X j))) (X i)) = X i
    rw [aeval_X,extendedSubstitution_map,AlgEquiv.coe_toAlgHom, e.apply_symm_apply,map_X]
  · apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,AlgHom.id_apply]
    change extendedSubstitution (F := F) e.symm.toAlgHom
      (aeval (fun j => MvPolynomial.map (algebraMap K F) (e (X j))) (X i)) = X i
    rw [aeval_X,extendedSubstitution_map,AlgEquiv.coe_toAlgHom, e.symm_apply_apply,map_X]

private theorem extendedX (e : MvPolynomial J K ≃ₐ[K] MvPolynomial J K) (i : J) :
    extendedEquiv (F := F) e (X i) = MvPolynomial.map (algebraMap K F) (e (X i)) :=
  aeval_X _ _

omit [Algebra K F] in
private theorem formalFields {y z : J → E}
    (e : MvPolynomial J F ≃ₐ[F] MvPolynomial J F)
    (eq : (aeval y : MvPolynomial J F →ₐ[F] E).comp e.toAlgHom = aeval z) :
    IntermediateField.adjoin F (Set.range z) = IntermediateField.adjoin F (Set.range y) := by
  have one {u v : J → E} (G : MvPolynomial J F →ₐ[F] MvPolynomial J F)
      (h : (aeval u : MvPolynomial J F →ₐ[F] E).comp G = aeval v) :
      IntermediateField.adjoin F (Set.range v) ≤ IntermediateField.adjoin F (Set.range u) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have ej := DFunLike.congr_fun h (X j)
    rw [AlgHom.comp_apply,aeval_X] at ej
    rw [← ej]
    have mem : aeval u (G (X j)) ∈ Algebra.adjoin F (Set.range u) := by
      rw [← aeval_range]
      exact ⟨_,rfl⟩
    exact (Algebra.adjoin_le (S := (IntermediateField.adjoin F (Set.range u)).toSubalgebra)
      (IntermediateField.subset_adjoin F _)) mem
  apply le_antisymm (one e.toAlgHom eq)
  apply one e.symm.toAlgHom
  rw [← eq,AlgHom.comp_assoc]
  simp

omit [Algebra K F] in
private theorem diagonalEquiv (c : J → F) (nz : ∀ i, c i ≠ 0) :
    ∃ e : MvPolynomial J F ≃ₐ[F] MvPolynomial J F, ∀ i, e (X i) = C (c i) * X i := by
  let G (i : J) : MvPolynomial J F := C (c i) * X i
  let H (i : J) : MvPolynomial J F := C (c i)⁻¹ * X i
  have h₁ : (aeval G).comp (aeval H) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,H,map_mul,aeval_C,algebraMap_eq,G,AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (nz i),map_one,one_mul]
  have h₂ : (aeval H).comp (aeval G) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,G,map_mul,aeval_C,algebraMap_eq,H,AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (nz i),map_one,one_mul]
  refine ⟨AlgEquiv.ofAlgHom (aeval G) (aeval H) h₁ h₂,?_⟩
  intro i
  exact aeval_X _ _

end ScalarExtension

private theorem taylorFactor {L : Type} [Field L] [Algebra K L] (k : ℕ) :
    CoeffExtension.rationalLaurent (K := L) (algebraMap L[X] (Functional.Rat L) (Polynomial.X ^ k)) =
      Functional.formalMap (K := K) (L := L) (PowerSeries.X ^ k) := by
  rw [CoeffExtension.rationalLaurent,IsFractionRing.lift_algebraMap]
  simp [CoeffExtension.polynomialLaurent,Functional.formalMap,CoeffExtension.extend]

open JetTransport in
private theorem ordinaryFormalEvaluation {J : Type} [Fintype J] {L : Type} [Field L] [Algebra K L]
    (g : J → Series) (m : ℕ) :
    let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
    let y := fun i : J × Fin m => Functional.formalMap (K := K) (L := L) (euler i.2.val (g i.1))
    let z := fun i : J × Fin m => Functional.formalMap (K := K) (L := L)
      (PowerSeries.derivative^[i.2.val] (g i.1))
    ∃ e : MvPolynomial (J × Fin m) (Functional.Rat L) ≃ₐ[Functional.Rat L]
        MvPolynomial (J × Fin m) (Functional.Rat L),
      (aeval y).comp e.toAlgHom = aeval z := by
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let _ : Algebra K (Functional.Rat L) := (Functional.constMap (K := K) (L := L)).toAlgebra
  let F := Functional.Rat L
  let φ := Functional.formalMap (K := K) (L := L)
  let y (i : J × Fin m) := φ (euler i.2.val (g i.1))
  let v (r : ℕ) (i : J × Fin m) := φ (weighted r i.2.val (g i.1))
  have aux (r : ℕ) : ∃ e : MvPolynomial (J × Fin m) F ≃ₐ[F] MvPolynomial (J × Fin m) F,
      (aeval y).comp e.toAlgHom = aeval (v r) := by
    induction r with
    | zero =>
      refine ⟨AlgEquiv.refl,?_⟩
      apply algHom_ext
      intro i
      simp [v,y,weighted_zero]
    | succ r ih =>
      obtain ⟨e,he⟩ := ih
      let d (i : J × Fin m) := i.2.val
      let b (i : J × Fin m) : K := if r < d i then -(r:K) else 0
      let T := stepEquiv d predJet (fun _ => 1) b (fun _ => one_ne_zero)
      let E := extendedEquiv (F := F) T
      refine ⟨E.trans e,?_⟩
      change (aeval y).comp (e.toAlgHom.comp E.toAlgHom) = _
      rw [← AlgHom.comp_assoc,he]
      apply algHom_ext
      intro i
      rw [AlgHom.comp_apply,aeval_X]
      change aeval (v r) (E (X i)) = _
      change aeval (v r) (extendedEquiv T (X i)) = _
      rw [extendedX]
      change aeval (v r) (MvPolynomial.map (algebraMap K F)
        (aeval (stepPolynomials d predJet (fun _ => 1) b) (X i))) = _
      rw [aeval_X, stepPolynomials, map_add, map_mul, map_C, map_X, map_one,
        map_add,map_mul,aeval_C,map_one,one_mul,aeval_X]
      unfold v
      rw [weighted_next,map_add]
      by_cases hr : r < i.2.val
      · have hd : d (predJet i) < d i := by
          change i.2.val - 1 < i.2.val
          omega
        rw [ite_eq_left hd,ite_eq_left hr,map_mul,map_C,map_X,map_mul,aeval_C,aeval_X,
          Algebra.smul_def,map_mul,formalScalar]
        have hb : b i = -(r : K) := ite_eq_left hr
        rw [hb]
        rfl
      · by_cases hd : d (predJet i) < d i
        · have hb : b i = 0 := ite_eq_right hr
          simp only [ite_eq_left hd,ite_eq_right hr,hb,map_zero,zero_mul,add_zero]
        · simp only [ite_eq_right hd,ite_eq_right hr,map_zero,add_zero]
  obtain ⟨e,he⟩ := aux m
  let c (i : J × Fin m) : F :=
    (algebraMap L[X] F (Polynomial.X ^ i.2.val))⁻¹
  have cn (i : J × Fin m) : c i ≠ 0 :=
    inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr
      (pow_ne_zero _ Polynomial.X_ne_zero))
  obtain ⟨T,hT⟩ := diagonalEquiv c cn
  refine ⟨T.trans e,?_⟩
  change (aeval y).comp (e.toAlgHom.comp T.toAlgHom) = _
  rw [← AlgHom.comp_assoc,he]
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  change aeval (v m) (T (X i)) = φ (PowerSeries.derivative^[i.2.val] (g i.1))
  rw [hT,map_mul,aeval_C,aeval_X]
  have fac : weighted m i.2.val (g i.1) =
      (PowerSeries.X ^ i.2.val) * PowerSeries.derivative^[i.2.val] (g i.1) := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [I4Base.weighted,LinearMap.coe_mk,AddHom.coe_mk,PowerSeries.coeff_mk,
      mix,min_eq_right i.2.isLt.le,Nat.sub_eq_zero_of_le i.2.isLt.le,pow_zero,mul_one,falling_eq]
    by_cases h : i.2.val ≤ n
    · rw [ite_eq_left h,PowerSeries.coeff_iterate_derivative,
        ← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel h]
    · rw [ite_eq_right h,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul]
  have ct : algebraMap F (LaurentSeries L) (c i) = (φ (PowerSeries.X ^ i.2.val))⁻¹ := by
    change CoeffExtension.rationalLaurent (K := L)
      (algebraMap L[X] F (Polynomial.X ^ i.2.val))⁻¹ = _
    rw [map_inv₀,taylorFactor]
  have nf : φ (PowerSeries.X ^ i.2.val) ≠ 0 := by
    intro hz
    have hc := (map_ne_zero_iff _ (algebraMap F (LaurentSeries L)).injective).mpr (cn i)
    exact hc (by rw [ct,hz,inv_zero])
  change _ * φ (weighted m i.2.val (g i.1)) = _
  rw [fac,map_mul,ct,inv_mul_cancel_left₀ nf]

private theorem ordinaryFromNormalized {J : Type} [Fintype J] {L : Type}
    [Field L] [Algebra K L] (g G : J × Fin m → Series) (base : J → Series)
    (c : J × Fin m → K) (cn : ∀ i, c i ≠ 0)
    (eul : ∀ i, euler i.2.val (base i.1) = c i • g i)
    (ord : ∀ i, G i = PowerSeries.derivative^[i.2.val] (base i.1)) :
    let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
    let y := fun i => Functional.formalMap (K := K) (L := L) (g i)
    let z := fun i => Functional.formalMap (K := K) (L := L) (G i)
    ∃ e : MvPolynomial (J × Fin m) (Functional.Rat L) ≃ₐ[Functional.Rat L]
        MvPolynomial (J × Fin m) (Functional.Rat L),
      (aeval y).comp e.toAlgHom = aeval z := by
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let d (i : J × Fin m) := Functional.constMap (L := L) (c i)
  have dn (i : J × Fin m) : d i ≠ 0 :=
    (map_ne_zero_iff _ (Functional.constMap (K := K) (L := L)).injective).mpr (cn i)
  obtain ⟨T,ht⟩ := diagonalEquiv d dn
  let φ := Functional.formalMap (K := K) (L := L)
  have tr : (aeval (fun i => φ (g i))).comp T.toAlgHom =
      aeval (fun (i : J × Fin m) => φ (euler i.2.val (base i.1))) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    change aeval (fun i => φ (g i)) (T (X i)) = φ (euler i.2.val (base i.1))
    rw [ht,map_mul,aeval_C,aeval_X,eul,Algebra.smul_def,map_mul,formalScalar]
    rfl
  obtain ⟨E,he⟩ := ordinaryFormalEvaluation (L := L) base m
  refine ⟨E.trans T,?_⟩
  change (aeval (fun i => φ (g i))).comp (T.toAlgHom.comp E.toAlgHom) = aeval (fun i => φ (G i))
  rw [← AlgHom.comp_assoc,tr,he]
  simp only [ord]
  rfl

/-- **Corollary 16.4**, the functions and their ordinary derivatives. The statement is that of
`I4Base.SeedBox.ordinaryFunctional`. Uses: none. -/
theorem rectangle_functions (hs : PrimeSet S) (sn : S.Nonempty) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) :
    ∃ r : Grid N × Fin m → Disc.Regular embed,
      (∀ i, Disc.series embed (r i) = rhs h N m i) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
        let z := fun i => Functional.formalMap (K := K) (L := L) (ordinarySeries N f i)
        let w := fun (j : Fin m) (p : S) => Functional.constMap (L := L) (jetWeight S j.val p)
        let b := fun i => Functional.regularMap (L := L) embed (r i)
        AlgebraicIndependent (Functional.Rat L) (z ∘ rimInclusion) ∧
          IntermediateField.adjoin (Functional.Rat L) (Set.range z) =
            IntermediateField.adjoin (Functional.Rat L) (Set.range (z ∘ rimInclusion)) ∧
          Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range z)) =
            (boxSize N m : Cardinal) ∧
          ∃ T : MvPolynomial (Grid N × Fin m) (Functional.Rat L) ≃ₐ[Functional.Rat L]
                MvPolynomial (Grid N × Fin m) (Functional.Rat L),
            RingHom.ker (aeval z).toRingHom = Ideal.comap T.toAlgHom.toRingHom (jetRows w b) := by
  obtain ⟨r,hr,norm⟩ := jets_functional hs sn eq N m
  refine ⟨r,hr,?_⟩
  intro L field alg
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let φ := Functional.formalMap (K := K) (L := L)
  let c (i : Grid N × Fin m) := (index S i.1.val : K)^i.2.val
  have cn (i : Grid N × Fin m) : c i ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs i.1.val).ne')
  have eul (i : Grid N × Fin m) :
      euler i.2.val (shifts N f i.1) = c i • jets N f m i := eulerDilate _ _ _
  obtain ⟨T,ht⟩ := ordinaryFromNormalized (L := L) (jets N f m) (ordinarySeries N f)
    (shifts N f) c cn eul (fun _ => rfl)
  obtain ⟨R,hrim⟩ := ordinaryFromNormalized (L := L) (jets N f m ∘ rimInclusion)
    (ordinarySeries N f ∘ rimInclusion) (fun a : Rim N => shifts N f a.val)
    (c ∘ rimInclusion) (fun i => cn (rimInclusion i)) (fun i => eul (rimInclusion i)) (fun _ => rfl)
  obtain ⟨ai,fields,rank,ideal⟩ := norm L
  let y (i : Grid N × Fin m) := φ (jets N f m i)
  let z (i : Grid N × Fin m) := φ (ordinarySeries N f i)
  change (aeval y).comp T.toAlgHom = aeval z at ht
  change (aeval (y ∘ rimInclusion)).comp R.toAlgHom = aeval (z ∘ rimInclusion) at hrim
  have fullEq := formalFields T ht
  have rimEq := formalFields R hrim
  have ai' : AlgebraicIndependent (Functional.Rat L) (z ∘ rimInclusion) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    rw [← hrim]
    exact (algebraicIndependent_iff_injective_aeval.mp ai).comp R.injective
  have ide : RingHom.ker (aeval z).toRingHom =
      Ideal.comap T.toAlgHom.toRingHom (RingHom.ker (aeval y).toRingHom) := by
    rw [← ht]
    rfl
  exact ⟨ai',fullEq.trans (fields.trans rimEq.symm),fullEq ▸ rank,T,
    ide.trans (congrArg (Ideal.comap T.toAlgHom.toRingHom) ideal)⟩

end CandidateI.Printed

/-- The statement is exactly that of `I4Base.SeedBox.ordinaryFunctional`. -/
example : type_of% @CandidateI.Printed.rectangle_functions = type_of% @I4Base.SeedBox.ordinaryFunctional := rfl

end

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let provider : Name := ``ArticleI.Manuscript.reciprocalWithReleasedProvider
  let bad : List Name := [provider, `w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
    `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
  let mods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  let size ← checkUnion #[``CandidateI.Printed.rectangle_functions, ``CandidateI.Printed.jets_functional] bad mods
  unless (unionClosure (← getEnv) #[``I4Base.SeedBox.ordinaryFunctional]).contains provider do
    throwError "the control failed: the old theorem does not reach the provider"
  logInfo m!"rectangle_functions: closure free of the provider and of Matveev (union {size})"
