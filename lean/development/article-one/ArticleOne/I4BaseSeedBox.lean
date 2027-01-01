import ArticleOne.I4BaseJetsR4
import ArticleOne.I4BaseReduced

noncomputable section
namespace I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {f : Series} {h : Option Label}

def Equation (h : Option Label) (f : Series) :=
  PowerSeries.constantCoeff f = 0 ∧ f = basisSeed h + ∑ p : S, V p.val f

abbrev jetWeight (S : Alphabet) (k : ℕ) (p : S) : K := (p.val : K)^k
abbrev jetDen (S : Alphabet) (k : ℕ) := den S (jetWeight S k)

theorem denAction (hs : PrimeSet S) (w : S → K) {g : Series}
    (hz : PowerSeries.constantCoeff g = 0) :
    applyOp S (den S w) g = g - ∑ p, w p • V p.val g := by
  let L : MvPolynomial S K →+ Series :=
    ⟨⟨fun P => applyOp S P g,opZero _⟩,fun _ _ => opAdd _ _ _⟩
  have step (p : S) : L (C (-w p) * X p) = -(w p • V p.val g) := by
    change applyOp S _ _ = _
    have a := opPrimePower hs p 1 hz
    rw [pow_one,pow_one] at a
    rw [opMul hs _ _ hz,opC,a,neg_smul]
  change L (den S w) = _
  rw [den,map_add,map_sum]
  simp_rw [step]
  rw [Finset.sum_neg_distrib,← sub_eq_add_neg]
  change applyOp S 1 _ - _ = _
  rw [opOne]

theorem eulerEquation (hs : PrimeSet S) (eq : Equation (S := S) h f) (k : ℕ) :
    PowerSeries.constantCoeff (euler k f) = 0 ∧
      applyOp S (jetDen S k) (euler k f) = basisSeed (Operators.eulerLabel k h) := by
  have zero : PowerSeries.constantCoeff (euler k f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeffEuler,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,eq.1,mul_zero]
  have e := congrArg (weighted 0 k) eq.2
  simp only [map_add,map_sum,weighted_zero,Operators.eulerSeed,eulerDilate] at e
  exact ⟨zero,(denAction hs _ zero).trans (sub_eq_of_eq_add e)⟩

def row (S : Alphabet) (k : ℕ) (a : S →₀ ℕ) : RowRing S :=
  ((jetDen S k : MvPolynomial S K) : RowRing S)⁻¹ * (monomial a (1 : K) : MvPolynomial S K)

theorem denRow (k : ℕ) (a : S →₀ ℕ) :
    (jetDen S k : RowRing S) * row S k a = (monomial a (1 : K) : MvPolynomial S K) := by
  have u : MvPowerSeries.constantCoeff (jetDen S k : RowRing S) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq,origin]
  rw [row,← mul_assoc,MvPowerSeries.mul_inv_cancel _ (u ▸ one_ne_zero),one_mul]

theorem row_regular (k : ℕ) (a : S →₀ ℕ) : RegularOperator S (row S k a) :=
  ⟨_,_,origin _,denRow k a⟩

def labels (h : Option Label) (m : ℕ) : Labels :=
  Finset.univ.image (fun k : Fin m => Operators.eulerLabel k.val h)

def vectors (h : Option Label) (N : S → ℕ) (m : ℕ) (i : Grid N × Fin m)
    (j : labels h m) : RowRing S :=
  if j.val = Operators.eulerLabel i.2.val h then row S i.2.val i.1.val else 0

theorem regularVectors (i : Grid N × Fin m) (j : labels h m) :
    RegularOperator S (vectors h N m i j) := by
  unfold vectors
  split
  · exact row_regular _ _
  · exact ⟨0,1,by simp,by simp⟩

def jets (N : S → ℕ) (f : Series) (m : ℕ) (i : Grid N × Fin m) : Series :=
  shifts N (euler i.2.val f) i.1

theorem jetsAction (hs : PrimeSet S) (eq : Equation (S := S) h f) (i : Grid N × Fin m) :
    jets N f m i = Operators.action hs (vectors h N m i) := by
  let d := jetDen S i.2.val
  let t := Operators.eulerLabel i.2.val h
  have nd : d ≠ 0 := fun e => by simpa [d,e] using origin (jetWeight S i.2.val)
  let lab : labels h m := ⟨t,mem_image.mpr ⟨i.2,mem_univ _,rfl⟩⟩
  let M := monomial i.1.val (1 : K)
  let P (j : labels h m) := if j = lab then M else 0
  have clear (j : labels h m) : (d : RowRing S) * vectors h N m i j = (P j : RowRing S) := by
    by_cases hj : j = lab
    · subst j
      simpa [d,vectors,P,M,lab,t] using denRow (S := S) i.2.val i.1.val
    · have hval : j.val ≠ t := fun e => hj (Subtype.ext e)
      change j.val ≠ Operators.eulerLabel i.2.val h at hval
      simp [vectors,P,hj,hval]
  have ⟨zero,base⟩ := eulerEquation hs eq i.2.val
  have sh : jets N f m i = applyOp S M (euler i.2.val f) := (opMonomial _ _).symm
  apply uniqueness hs nd
  · rw [sh,opNormalized _ zero,Operators.action_zero]
  rw [Operators.action_clear hs _ d P clear,sh,← opMul hs _ _ zero,mul_comm,
      opMul hs _ _ zero,base,expression,Finset.sum_eq_single lab]
  · simp [P,lab,t]
  · intro j _ hj
    simp [P,hj,opZero]
  · exact fun hn => (hn (mem_univ _)).elim

theorem boundaryClasses (hs : PrimeSet S) (sn : S.Nonempty)
    (eq : Equation (S := S) h f) (N : S → ℕ) (m : ℕ) :
    LinearIndependent K (cl ∘ fun p : Rim N × Fin m =>
      jets N f m (p.1.val,p.2)) := by
  let I := Rim N × Fin m
  let A (i : I) := vectors h N m (i.1.val,i.2)
  have he (i : I) := jetsAction hs eq (m := m) (i.1.val,i.2)
  have reg (i : I) (j : labels h m) := regularVectors (i := (i.1.val,i.2)) (h := h) j
  let a (i : Rim N) := i.val.val
  let B (i : I) := row S i.2.val (a i.1)
  have nz (j : Fin m) (p : S) : jetWeight S j.val p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p p.property).ne_zero)
  obtain ⟨p,hp⟩ := sn
  have wn (j : Fin m) : jetWeight S j.val ≠ 0 := fun h =>
    nz j ⟨p,hp⟩ (congrFun h ⟨p,hp⟩)
  have sep (i j : Fin m) (div : jetDen S i.val ∣ jetDen S j.val) : i = j := by
    apply Fin.ext
    have same := congrFun (denSeparate (wn i) (wn j) div) (⟨p,hp⟩ : S)
    have ee : p^i.val = p^j.val := by exact_mod_cast same
    exact (pow_right_strictMono₀ (hs p hp).one_lt).injective ee
  have ind : IndependentSymbols B := by
    apply blockSymbols (fun j : Fin m => jetDen S j.val) (fun j => denPrime (wn j)) sep
      B (fun i => monomial (a i.1) (1 : K)) (fun i => denRow i.2.val (a i.1))
    intro j
    exact boundarySymbols (N := N) (nz j) a
      (fun _ _ e => Subtype.ext (Subtype.ext e)) (fun i => i.val.property) (fun i => i.property)
      (fun i => B (i,j)) (fun i => denRow j.val (a i))
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have hr : (∑ i, c i • Operators.action hs (A i)) ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    simpa only [map_sum,map_smul,Function.comp_apply,he] using zero
  have hp := (Operators.actionCriterion hs A reg c).mp hr
  choose P hP using fun j => Operators.mem_polynomialRows.mp (hp j)
  have total (i : I) : ∑ j : labels h m, A i j = B i := by
    let j₀ : labels h m := ⟨_,mem_image.mpr ⟨i.2,mem_univ _,rfl⟩⟩
    rw [Finset.sum_eq_single_of_mem j₀ (mem_univ _) (fun j _ hj => ?_)]
    · simp [A,B,a,vectors,j₀]
    · have hval : j.val ≠ Operators.eulerLabel i.2.val h := fun h => hj (Subtype.ext h)
      simp [A,vectors,hval]
  apply ind c (∑ j, P j) _ i
  change _ = Operators.rowInclusion S _
  rw [map_sum]
  change _ = ∑ j : labels h m, (P j : RowRing S)
  simp_rw [hP]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : RowRing S => c i • z) (total i).symm

theorem jetRecurrence (hs : PrimeSet S) (eq : Equation (S := S) h f)
    (a : Grid N) (inner : ¬ Outer a) (j : Fin m) :
    jets N f m (a,j) = V (index S a.val) (basisSeed (Operators.eulerLabel j.val h)) +
      ∑ p, jetWeight S j.val p • jets N f m (advance a inner p,j) := by
  obtain ⟨zero,base⟩ := eulerEquation hs eq j.val
  rw [denAction hs _ zero] at base
  have he := sub_eq_iff_eq_add.mp base
  have d := (indexPos hs a.val).ne'
  let H : Series →ₐ[K] Series := PowerSeries.expand (index S a.val) d
  have hh := congrArg H he
  simp only [map_add,map_sum,map_smul] at hh
  change V (index S a.val) (euler j.val f) = _
  rw [Vexpand d,hh,← Vexpand d]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [show H (V p.val (euler j.val f)) = V (index S a.val) (V p.val (euler j.val f)) from
    (Vexpand d _).symm,Vcompose d (hs p p.property).ne_zero,← shiftIndex a inner p]
  rfl

theorem rhsAllowed (hs : PrimeSet S) (h : Option Label) (a : S →₀ ℕ) :
    AllowedRHS (V (index S a) (basisSeed h)) := by
  apply seedSpaceAllowed
  exact dilateMem (indexPos hs a) (seedMem h)

theorem rhsRational (hs : PrimeSet S) (h : Option Label) (a : S →₀ ℕ) :
    V (index S a) (basisSeed h) ∈ rational := by
  obtain ⟨_,N,D,eq,_⟩ := rhsAllowed hs h a
  exact ⟨N,D,eq⟩

theorem jetSolutions (hs : PrimeSet S) (eq : Equation (S := S) h f) :
    ∀ (i : Grid N × Fin m), SolutionOn S (jets N f m i) := by
  intro i
  rw [jetsAction hs eq]
  exact Operators.solutions hs (vectors h N m) regularVectors i

theorem jetPolynomial (hs : PrimeSet S) (eq : Equation (S := S) none f) :
    ∀ (i : Grid N × Fin m), PolynomialSolution S (jets N f m i) := by
  intro i
  rw [jetsAction hs eq]
  refine Operators.impulsePolynomial hs _ (regularVectors i) ?_
  intro j hj
  change (if j.val = none then _ else _) = _
  simp [hj]

theorem zeroOrderJets (i : Grid N × Fin 1) : jets N f 1 i = shifts N f i.1 := by
  simp [jets,euler]

theorem zeroOrderRankFormula (N : S → ℕ) :
    boxSize N 1 = (∏ p, N p) - ∏ p, (N p - 1) := by
  simp [boxSize]

end I4Base.SeedBox
