import ArticleOne.I4BaseSeedBoxFormalOrdinary

noncomputable section
namespace I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical Polynomial
variable {S : Alphabet} {N : S → ℕ} {m : ℕ}

def conductorOne : Label :=
  ⟨1,by decide,1,DirichletCharacter.isPrimitive_one_level_one,0⟩

theorem conductorOneSeed (n : ℕ) :
    PowerSeries.coeff n (basisSeed (some conductorOne)) = if n = 0 then 0 else 1 := by
  simp only [basisSeed,seed,PowerSeries.coeff_mk,seedSequence,labelValue]
  change (if n = 0 then 0 else (n:K)^0 * (1 : DirichletCharacter K 1) (n : ZMod 1)) = _
  rw [Subsingleton.elim (n : ZMod 1) 1,map_one,pow_zero,one_mul]

def rectangleLabels (j : Fin 2) : Option Label :=
  if j.val = 0 then none else some conductorOne

@[simp] theorem rectangleLabels_zero : rectangleLabels 0 = none := rfl
@[simp] theorem rectangleLabels_one : rectangleLabels 1 = some conductorOne := rfl

theorem rectangleLabels_injective : Function.Injective rectangleLabels := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [rectangleLabels]

def jointLabels (l : Fin m → Option Label) : Labels := univ.image l

def jointLabel (l : Fin m → Option Label) (j : Fin m) : jointLabels l :=
  ⟨l j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

def jointVectors (l : Fin m → Option Label) (i : Grid N × Fin m) (q : jointLabels l) : RowRing S :=
  if q.val = l i.2 then row S 0 i.1.val else 0

def jointShifts (f : Fin m → Series) (i : Grid N × Fin m) : Series := shifts N (f i.2) i.1

theorem jointRegular (l : Fin m → Option Label) (i : Grid N × Fin m) (q : jointLabels l) :
    RegularOperator S (jointVectors l i q) := by
  unfold jointVectors
  split
  · exact row_regular _ _
  · exact ⟨0,1,by simp,by simp⟩

theorem jointAction (hs : PrimeSet S) (l : Fin m → Option Label) (f : Fin m → Series)
    (eq : ∀ j, Equation (S := S) (l j) (f j)) (i : Grid N × Fin m) :
    jointShifts f i = Operators.action hs (jointVectors l i) := by
  let d := jetDen S 0
  let lab := jointLabel l i.2
  let M := monomial i.1.val (1 : K)
  let P (q : jointLabels l) := if q = lab then M else 0
  have nd : d ≠ 0 := fun e => by simpa [d,e] using origin (jetWeight S 0)
  have clear (q : jointLabels l) : (d : RowRing S) * jointVectors l i q = (P q : RowRing S) := by
    by_cases h : q = lab
    · subst q
      simpa [d,jointVectors,P,M,lab,jointLabel] using denRow (S := S) 0 i.1.val
    · have hval : q.val ≠ l i.2 := fun e => h (Subtype.ext e)
      simp [jointVectors,P,h,hval]
  have base : applyOp S d (f i.2) = basisSeed (l i.2) := by
    change applyOp S (jetDen S 0) (f i.2) = _
    rw [denAction hs _ (eq i.2).1]
    simp only [jetWeight,pow_zero,one_smul]
    exact sub_eq_of_eq_add (eq i.2).2
  have sh : jointShifts f i = applyOp S M (f i.2) := (opMonomial _ _).symm
  apply uniqueness hs nd
  · rw [sh,opNormalized _ (eq i.2).1,Operators.action_zero]
  rw [Operators.action_clear hs _ d P clear,sh,← opMul hs _ _ (eq i.2).1,mul_comm,
      opMul hs _ _ (eq i.2).1,base,expression,Finset.sum_eq_single lab]
  · simp [P,lab,jointLabel]
  · intro j _ hj
    simp [P,hj,opZero]
  · exact fun hn => (hn (mem_univ _)).elim

theorem jointBoundary (hs : PrimeSet S) (l : Fin m → Option Label) (distinct : Function.Injective l)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j)) :
    LinearIndependent K (cl ∘ (jointShifts (N := N) f ∘ rimInclusion)) := by
  let I := Rim N × Fin m
  let A (i : I) := jointVectors l (rimInclusion i)
  apply Fintype.linearIndependent_iff.mpr
  intro c z i
  have hr : (∑ i, c i • Operators.action hs (A i)) ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    simpa only [map_sum,map_smul,Function.comp_apply,A,← jointAction hs l f eq] using z
  have crit := (Operators.actionCriterion hs A
    (fun p q => jointRegular l (rimInclusion p) q) c).mp hr (jointLabel l i.2)
  obtain ⟨P,ep⟩ := Operators.mem_polynomialRows.mp crit
  let B (a : Rim N) := row S 0 a.val.val
  have bp : (∑ a : Rim N, c (a,i.2) • B a) = (P : RowRing S) := by
    rw [ep,Fintype.sum_prod_type,Finset.sum_comm]
    unfold A jointVectors
    simp only [jointLabel,distinct.eq_iff]
    rw [Finset.sum_eq_single_of_mem i.2 (mem_univ _) (fun j _ hj => by
      exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hj])]
    simp [B]
  have free := boundarySymbols (N := N) (w := jetWeight S 0)
    (fun _ => by simp [jetWeight]) (fun a : Rim N => a.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))
    (fun a => a.val.property) (fun a => a.property) B (fun a => denRow 0 a.val.val)
  exact free (fun a => c (a,i.2)) P bp i.1

theorem jointSolutions (hs : PrimeSet S) (l : Fin m → Option Label)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j)) (i : Grid N × Fin m) :
    SolutionOn S (jointShifts f i) := by
  rw [jointAction hs l f eq]
  exact Operators.solutions hs (jointVectors l) (jointRegular l) i

private theorem eulerLabel_zero (h : Option Label) : Operators.eulerLabel 0 h = h := by
  cases h <;> simp [Operators.eulerLabel]

def jointRhs (l : Fin m → Option Label) (i : Grid N × Fin m) :=
  V (index S i.1.val) (basisSeed (l i.2))

theorem jointRecurrence (hs : PrimeSet S) (l : Fin m → Option Label)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j))
    (a : Grid N) (d : ¬ Outer a) (j : Fin m) :
    jointShifts f (a,j) = jointRhs l (a,j) + ∑ p, jointShifts f (advance a d p,j) := by
  simpa only [zeroOrderJets,Fin.val_zero,eulerLabel_zero,jetWeight,pow_zero,one_smul,
    jointShifts,jointRhs] using jetRecurrence hs (eq j) a d (0 : Fin 1)

theorem jointRhsValue (hs : PrimeSet S) (l : Fin m → Option Label) {x : K} (ha : InDisc x)
    (i : Grid N × Fin m) : ∃ k : K, HasSum (term (jointRhs l i) (embed x)) (embed k) := by
  simpa only [rhs,Fin.val_zero,eulerLabel_zero,jointRhs] using
    rhsValue (h := l i.2) hs ha (i.1,(0 : Fin 1))

theorem jointValueRecurrence (hs : PrimeSet S) (l : Fin m → Option Label)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j))
    {x : K} {y : Grid N × Fin m → ℂ} {b : Grid N × Fin m → K}
    (vals : Values (jointShifts f) x y)
    (rhsval : ∀ i, HasSum (term (jointRhs l i) (embed x)) (embed (b i)))
    (a : Grid N) (d : ¬ Outer a) (j : Fin m) :
    y (a,j) = embed (b (a,j)) + ∑ p, embed (1:K) * y (advance a d p,j) := by
  have t := (rhsval (a,j)).add
    (linearSum (fun p => vals (advance a d p,j)) (fun _ => 1))
  have vv := vals (a,j)
  rw [jointRecurrence hs l f eq a d j] at vv
  apply vv.unique
  have eqterm : term (jointRhs l (a,j) + ∑ p, jointShifts f (advance a d p,j)) (embed x) =
      fun n => term (jointRhs l (a,j)) (embed x) n +
        term (∑ p, jointShifts f (advance a d p,j)) (embed x) n := by
    funext n
    simp only [term,map_add,add_mul]
  rw [eqterm]
  simpa only [one_smul] using t

theorem jointAtPoint (hs : PrimeSet S) (l : Fin m → Option Label) (distinct : Function.Injective l)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j))
    (N : S → ℕ) {x : K} (ha : InDisc x) (point : AtPoint S x) :
    ∃ (y : Grid N × Fin m → ℂ) (b : Grid N × Fin m → K),
      Values (jointShifts f) x y ∧
      (∀ i, HasSum (term (jointRhs l i) (embed x)) (embed (b i))) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (boxSize N m : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K] ℂ).toRingHom =
        jetRows (fun _ _ => 1) b := by
  let y (i : Grid N × Fin m) := germ (jointShifts f i) (embed x)
  have vs : Values (jointShifts f) x y := fun i =>
    (converges (jointSolutions hs l f eq i) _ ha.2).of_norm.hasSum
  have ind : AlgebraicIndependent K (y ∘ rimInclusion) :=
    (atPointIff ha).mp point _ (jointShifts f ∘ rimInclusion)
      (fun i => jointSolutions hs l f eq (rimInclusion i)) (jointBoundary hs l distinct f eq) _
      (fun i => vs (rimInclusion i))
  choose b bv using fun i : Grid N × Fin m => jointRhsValue hs l ha i
  have out := eliminateJetRows (F := K) (E := ℂ) (fun _ _ => 1) b y (jointValueRecurrence hs l f eq vs bv) ind
  exact ⟨y,b,vs,bv,ind,out⟩

theorem jointRhsRegular (hs : PrimeSet S) (l : Fin m → Option Label) (i : Grid N × Fin m) :
    ∃ r : Disc.Regular embed, Disc.series embed r = jointRhs l i := by
  simpa only [rhs,Fin.val_zero,eulerLabel_zero,jointRhs] using
    rhsInLocalization (h := l i.2) hs (i.1,(0 : Fin 1))

theorem jointFunctional (hs : PrimeSet S) (l : Fin m → Option Label) (distinct : Function.Injective l)
    (f : Fin m → Series) (eq : ∀ j, Equation (S := S) (l j) (f j)) (N : S → ℕ) :
    ∃ r : Grid N × Fin m → Disc.Regular embed,
      (∀ i, Disc.series embed (r i) = jointRhs l i) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
        let y := fun i : Grid N × Fin m => Functional.formalMap (K := K) (L := L) (jointShifts f i)
        let b := fun i => Functional.regularMap (L := L) embed (r i)
        AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) ∧
          IntermediateField.adjoin (Functional.Rat L) (Set.range y) =
            IntermediateField.adjoin (Functional.Rat L) (Set.range (y ∘ rimInclusion)) ∧
          Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range y)) =
            (boxSize N m : Cardinal) ∧
          RingHom.ker (aeval y).toRingHom = jetRows (fun _ _ => 1) b := by
  choose r hr using fun i : Grid N × Fin m => jointRhsRegular hs l i
  refine ⟨r,hr,?_⟩
  intro L field alg
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let y := fun i : Grid N × Fin m => Functional.formalMap (K := K) (L := L) (jointShifts f i)
  have ind : Function.Injective (functionEval (jointShifts f ∘ rimInclusion (N := N))) :=
    functionIndependentReciprocal (reciprocalWithReleasedProvider S hs)
      (fun i => jointSolutions hs l f eq (rimInclusion i)) (jointBoundary hs l distinct f eq)
  have ai0 : AlgebraicIndependent K[X] (jointShifts f ∘ rimInclusion (N := N)) :=
    (algebraicIndependent_iff_injective_aeval).mpr ind
  have ai : AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) :=
    CoeffExtension.extendRational _ ai0
  refine ⟨ai,eliminateJetRows _ _ y ?_ ai⟩
  intro a d j
  change Functional.formalMap (K := K) (L := L) (jointShifts f (a,j)) = _
  rw [jointRecurrence hs l f eq a d j,map_add,map_sum]
  have read := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed) (r (a,j))
  change Functional.formalMap (K := K) (L := L) (Disc.series embed (r (a,j))) =
    CoeffExtension.rationalLaurent (Functional.regularMap (L := L) embed (r (a,j))) at read
  rw [hr] at read
  rw [read]
  simp only [map_one,one_mul]
  rfl

theorem impulseSeed_eq_X : basisSeed none = (PowerSeries.X : Series) := by
  exact impulseSeed

theorem rectangleSeeds_ne : basisSeed none ≠ basisSeed (some conductorOne) := by
  intro eq
  have coeff := congrArg (PowerSeries.coeff (R := K) 2) eq
  rw [impulseSeed_eq_X, PowerSeries.coeff_X, conductorOneSeed] at coeff
  simp at coeff

abbrev rectanglePrimes : Alphabet := {2,3}

def rectangleLengths (p q : ℕ) (i : rectanglePrimes) : ℕ :=
  if i.val = 2 then p else q

theorem rectangleSize {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    boxSize (rectangleLengths p q) 2 = 2 * (p + q - 1) := by
  have twoFactors (F : ℕ → ℕ) : (∏ i : rectanglePrimes, F i.val) = F 2 * F 3 := by
    rw [Finset.prod_coe_sort rectanglePrimes F]
    change (∏ i ∈ ({2,3} : Alphabet), F i) = _
    rw [Finset.prod_insert (by decide : 2 ∉ ({3} : Alphabet)), Finset.prod_singleton]
  unfold boxSize rectangleLengths
  rw [twoFactors (fun i => if i = 2 then p else q), twoFactors (fun i => (if i = 2 then p else q) - 1)]
  change (p * q - (p - 1) * (q - 1)) * 2 = 2 * (p + q - 1)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
  omega

theorem rectanglePrimeSet : PrimeSet rectanglePrimes := by
  intro p h
  simp only [rectanglePrimes, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> decide

/-- The two seeds of the printed example, at every nonzero algebraic point in the disc. -/
theorem jointRectangleAt {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (f : Fin 2 → Series) (eq : ∀ j, Equation (S := rectanglePrimes) (rectangleLabels j) (f j))
    {x : K} (ha : InDisc x) :
    let N := rectangleLengths p q
    ∃ (y : Grid N × Fin 2 → ℂ) (b : Grid N × Fin 2 → K),
      Values (jointShifts f) x y ∧
      (∀ i, HasSum (term (jointRhs rectangleLabels i) (embed x)) (embed (b i))) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = ((2 * (p + q - 1) : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin 2) K →ₐ[K] ℂ).toRingHom =
        jetRows (fun _ _ => 1) b := by
  intro N
  have point := smallAlphabet MixedBaseMahler.twoPrimes rectanglePrimes rectanglePrimeSet (by decide) x ha
  obtain ⟨y,b,vals,rhs,ind,fieldEq,rank,ideal⟩ :=
    jointAtPoint rectanglePrimeSet rectangleLabels rectangleLabels_injective f eq N ha point
  rw [show boxSize N 2 = 2 * (p + q - 1) from rectangleSize hp hq] at rank
  exact ⟨y,b,vals,rhs,ind,fieldEq,rank,ideal⟩

theorem jointRectangleFunctional {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (f : Fin 2 → Series) (eq : ∀ j, Equation (S := rectanglePrimes) (rectangleLabels j) (f j)) :
    let N := rectangleLengths p q
    ∃ r : Grid N × Fin 2 → Disc.Regular embed,
      (∀ i, Disc.series embed (r i) = jointRhs rectangleLabels i) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
        let y := fun i : Grid N × Fin 2 => Functional.formalMap (K := K) (L := L) (jointShifts f i)
        let b := fun i => Functional.regularMap (L := L) embed (r i)
        AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) ∧
          IntermediateField.adjoin (Functional.Rat L) (Set.range y) =
            IntermediateField.adjoin (Functional.Rat L) (Set.range (y ∘ rimInclusion)) ∧
          Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range y)) =
            ((2 * (p + q - 1) : ℕ) : Cardinal) ∧
          RingHom.ker (aeval y).toRingHom = jetRows (fun _ _ => 1) b := by
  intro N
  obtain ⟨r,hr,lift⟩ :=
    jointFunctional rectanglePrimeSet rectangleLabels rectangleLabels_injective f eq N
  refine ⟨r,hr,?_⟩
  intro L field alg
  simpa only [show boxSize N 2 = 2 * (p + q - 1) from rectangleSize hp hq] using lift L

end I4Base.SeedBox
