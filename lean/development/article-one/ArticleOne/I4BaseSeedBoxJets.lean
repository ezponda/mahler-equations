import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseSeedBoxFunctions

noncomputable section
namespace I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {h : Option Label} {f : Series}

private theorem convShifts (hs : PrimeSet S) (eq : Equation (S := S) h f) (a : Grid N) (k : ℕ) :
    Converges (euler k (shifts N f a)) := by
  let j : Fin (k+1) := ⟨k,by omega⟩
  have cv := converges (jetSolutions hs eq (a,j))
  rw [shifts,eulerDilate]
  intro z hz
  have h := cv z hz
  have h' := h.mul_left ‖embed ((index S a.val : K)^k)‖
  simpa only [jets,shifts,j,term,map_smul,smul_eq_mul,map_mul,norm_mul, mul_assoc] using h'

private theorem valueScale
    {x : K} {y : Grid N × Fin m → ℂ}
    (vals : Values (jets N f m) x y) (i : Grid N × Fin m) :
    germ (euler i.2.val (shifts N f i.1)) (embed x) =
      embed ((index S i.1.val : K)^i.2.val) * y i := by
  rw [shifts,eulerDilate]
  have z := (vals i).mul_left (embed ((index S i.1.val : K)^i.2.val))
  change (∑' n, term (((index S i.1.val : K)^i.2.val) • jets N f m i) (embed x) n) = _
  simpa only [term,map_smul,smul_eq_mul,map_mul,mul_assoc] using z.tsum_eq

open JetTransport in
theorem productOrdinaryEvaluation {J : Type} [Fintype J] (g : J → Series)
    (conv : ∀ j k, Converges (euler k (g j))) {x : K} (ha : InDisc x) (m : ℕ) :
    ∃ E : MvPolynomial (J × Fin m) K ≃ₐ[K] MvPolynomial (J × Fin m) K,
      (aeval (fun i : J × Fin m => germ (euler i.2.val (g i.1)) (embed x)) :
        MvPolynomial (J × Fin m) K →ₐ[K] ℂ).comp E.toAlgHom =
      aeval (fun i : J × Fin m => iteratedDeriv i.2.val (germ (g i.1)) (embed x)) := by
  let t := Equiv.sigmaEquivProd J (Fin m)
  let y (i : J × Fin m) := germ (euler i.2.val (g i.1)) (embed x)
  let z (i : J × Fin m) := iteratedDeriv i.2.val (germ (g i.1)) (embed x)
  obtain ⟨E,he⟩ := ordinaryEvaluation (fun _ : J => m) g conv x ha
  have relY : (aeval y : MvPolynomial (J × Fin m) K →ₐ[K] ℂ).comp
      (renameEquiv K t).toAlgHom = aeval (eulerValue g x) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    change aeval y (rename t (X i)) = _
    rw [rename_X,aeval_X]
    rfl
  have relZ : ((aeval (ordinaryValue (m := fun _ : J => m) g x)) :
      MvPolynomial (Initial (fun _ : J => m)) K →ₐ[K] ℂ).comp
      (renameEquiv K t.symm).toAlgHom = aeval z := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    change aeval (ordinaryValue (m := fun _ : J => m) g x) (rename t.symm (X i)) = _
    rw [rename_X,aeval_X]
    rfl
  refine ⟨((renameEquiv K t.symm).trans E).trans (renameEquiv K t),?_⟩
  change (aeval y).comp ((renameEquiv K t).toAlgHom.comp (E.toAlgHom.comp
    (renameEquiv K t.symm).toAlgHom)) = aeval z
  rw [← AlgHom.comp_assoc,relY,← AlgHom.comp_assoc,he,relZ]

private theorem ordinaryChange (hs : PrimeSet S) (eq : Equation (S := S) h f)
    {x : K} (ha : InDisc x) {y : Grid N × Fin m → ℂ} (vals : Values (jets N f m) x y) :
    ∃ E : MvPolynomial (Grid N × Fin m) K ≃ₐ[K] MvPolynomial (Grid N × Fin m) K,
      (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K] ℂ).comp E.toAlgHom =
        aeval (ordinary N f x) := by
  let c (i : Grid N × Fin m) := (index S i.1.val : K)^i.2.val
  have cn (i : Grid N × Fin m) : c i ≠ 0 := pow_ne_zero _
    (Nat.cast_ne_zero.mpr (indexPos hs i.1.val).ne')
  let T := JetTransport.stepEquiv (fun _ : Grid N × Fin m => 0) id c (fun _ => 0) cn
  have read := JetTransport.stepEvaluation (fun _ : Grid N × Fin m => 0) id c (fun _ => 0) cn
    (y := y) (z := fun i => germ (euler i.2.val (shifts N f i.1)) (embed x))
    (fun i => by simpa [c] using valueScale vals i)
  obtain ⟨E,e⟩ := productOrdinaryEvaluation (shifts N f) (convShifts hs eq) ha m
  refine ⟨E.trans T,?_⟩
  change (aeval y).comp (T.toAlgHom.comp E.toAlgHom) = _
  rw [← AlgHom.comp_assoc,read,e]
  rfl

private theorem rimOrdinaryIndependent (hs : PrimeSet S) (eq : Equation (S := S) h f)
    {x : K} (ha : InDisc x) {y : Grid N × Fin m → ℂ} (vals : Values (jets N f m) x y)
    (ai : AlgebraicIndependent K (y ∘ rimInclusion)) :
    AlgebraicIndependent K (ordinary (m := m) N f x ∘ rimInclusion) := by
  let c (i : Rim N × Fin m) := (index S i.1.val.val : K)^i.2.val
  have cn (i : Rim N × Fin m) : c i ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs i.1.val.val).ne')
  have ai' : AlgebraicIndependent K (fun i : Rim N × Fin m =>
      germ (euler i.2.val (shifts N f i.1.val)) (embed x)) :=
    scaleIndependent c cn (fun i => valueScale vals (rimInclusion i)) ai
  obtain ⟨E,e⟩ := productOrdinaryEvaluation (fun a : Rim N => shifts N f a.val)
    (fun a => convShifts hs eq a.val) ha m
  apply algebraicIndependent_iff_injective_aeval.mpr
  change Function.Injective (aeval (fun i : Rim N × Fin m =>
    iteratedDeriv i.2.val (germ (shifts N f i.1.val)) (embed x)))
  rw [← e]
  exact (algebraicIndependent_iff_injective_aeval.mp ai').comp E.injective

theorem ordinaryAt [ExternalInput.Evertse] (hs : PrimeSet S) (sn : S.Nonempty) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) {x : K} (ha : InDisc x) (regime : Regime S h x) :
    AlgebraicIndependent K (ordinary N f x ∘ rimInclusion (m := m)) ∧
      IntermediateField.adjoin K (Set.range (ordinary (m := m) N f x)) =
        IntermediateField.adjoin K (Set.range (ordinary N f x ∘ rimInclusion (m := m))) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinary (m := m) N f x))) =
        (boxSize N m : Cardinal) ∧
      ∃ (b : Grid N × Fin m → K)
        (E : MvPolynomial (Grid N × Fin m) K ≃ₐ[K] MvPolynomial (Grid N × Fin m) K),
        (∀ i, HasSum (term (rhs h N m i) (embed x)) (embed (b i))) ∧
        RingHom.ker (aeval (ordinary N f x) : MvPolynomial (Grid N × Fin m) K →ₐ[K] ℂ).toRingHom =
          Ideal.comap E.toAlgHom.toRingHom (jetRows (fun j => jetWeight S j.val) b) := by
  obtain ⟨y,b,vals,bvals,ai,fields,rank,ideal⟩ := jetsAt hs sn eq N m ha regime
  obtain ⟨E,e⟩ := ordinaryChange hs eq ha vals
  have fieldEq := JetTransport.fieldsOfEquiv E e
  have ide := JetTransport.idealOfEquiv E e
  have rimRank := rimOrdinaryIndependent hs eq ha vals ai
  refine ⟨rimRank,?_,fieldEq ▸ rank,b,E,bvals,ide.trans (congrArg (Ideal.comap E.toAlgHom.toRingHom) ideal)⟩
  -- The same substitutions on the rim identify its field with the normalized rim field.
  let c (i : Rim N × Fin m) := (index S i.1.val.val : K)^i.2.val
  have cn (i : Rim N × Fin m) : c i ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs i.1.val.val).ne')
  have se := scaleField c cn (fun i => valueScale vals (rimInclusion i))
  obtain ⟨H,hH⟩ := productOrdinaryEvaluation (fun a : Rim N => shifts N f a.val)
    (fun a => convShifts hs eq a.val) ha m
  exact fieldEq.trans (fields.trans (se.symm.trans (JetTransport.fieldsOfEquiv H hH).symm))

end I4Base.SeedBox
