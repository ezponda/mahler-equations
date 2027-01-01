import ArticleOne.I4DispersaR4Consumer
import ArticleOne.I4R4Final

/-! Run 102: Theorem 13.1 (rank and ideal, with offsets) at the complex place.
Copy of `I4Dispersa.R4.monomialSeed` and its private helpers from
`Dispersa/I4DispersaR4Consumer.lean` (Lean-I-R4), with one change: A(3) is taken from
`I4R4Final.third`, whose closure contains Matveev only, instead of from the bundled
`theoremAOfMatveevQ`, which also carries the face proof of A(1). -/

noncomputable section
namespace I4Dispersa.Run102
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Base.SeedBox I4Dispersa.R4
open scoped Classical
open MvPolynomial
variable {S : Alphabet} {I : Type} [Fintype I]

private def pureLabels : Labels := {none}
private def impulseLabel : pureLabels := ⟨none, Finset.mem_singleton_self _⟩

private theorem eq_impulseLabel (j : pureLabels) : j = impulseLabel :=
  Subtype.ext (Finset.mem_singleton.mp j.property)

private theorem pureAction (hs : PrimeSet S) (b : RowRing S) :
    action (L := pureLabels) hs (fun _ => b) = operateRow hs b PowerSeries.X := by
  unfold action
  rw [Finset.sum_eq_single impulseLabel]
  · erw [impulseSeed_eq_X]
  · intro j _ hj
    exact (hj (eq_impulseLabel j)).elim
  · simp

omit [Fintype I] in
private theorem pureClassRank (B : I → RowRing S) :
    Operators.classRank (L := pureLabels) (fun i _ => B i) = pureRank B := by
  let E : (pureLabels → RowRing S ⧸ polynomialRows S) ≃ₗ[K] (RowRing S ⧸ polynomialRows S) :=
    { toFun := fun f => f impulseLabel
      invFun := fun b _ => b
      left_inv := fun f => funext fun j => congrArg f (eq_impulseLabel j).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold Operators.classRank pureRank
  rw [← LinearEquiv.finrank_map_eq E, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem pureValueOfSum (hs : PrimeSet S) (B : I → RowRing S) {α : K}
    {y : I → ℂ} (vals : Values (fun i => operateRow hs (B i) PowerSeries.X) α y)
    (c : I → K) : pureValue (∑ i, c i • B i) α = ∑ i, embed (c i) * y i := by
  let F := operatorSeries hs (PowerSeries.X : Series)
  have f : operateRow hs (∑ i, c i • B i) PowerSeries.X =
      ∑ i, c i • operateRow hs (B i) PowerSeries.X := by
    change F _ = ∑ i, c i • F (B i)
    simp only [map_sum,map_smul]
  let b : Unit → RowRing S := fun _ => ∑ i, c i • B i
  let v : Unit → ℂ := fun _ => ∑ i, embed (c i) * y i
  have values : Values (fun i => operateRow hs (b i) PowerSeries.X) α v := by
    intro i
    change HasSum (term (operateRow hs (∑ i, c i • B i) PowerSeries.X) (embed α)) _
    rw [f]
    exact linearSum vals c
  have e := congrFun (I4Base.impulseValue hs b α v values) ()
  simpa only [Reduction.xi, map_zero, zero_add, b, v, pureValue] using e

/-- The rank and all affine generators in Theorem (sp:t), with any offsets
    and without an independence hypothesis on the list of classes. -/
theorem monomialSeedOfRealQ (mat : I4ExternalInputs.MatveevRealQ) (hs : PrimeSet S)
    (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
    {α : K} (ha : InDisc α) (β : I → K) :
    let ξ := Reduction.xi B embed α β
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) = (pureRank B : Cardinal) ∧
    RingHom.ker (aeval ξ).toRingHom = Ideal.span (pureRelations B α β) := by
  let A (i : I) (_ : pureLabels) := B i
  have r (i : I) (_ : pureLabels) : RegularOperator S (B i) := reg i
  have eq (i : I) : action hs (A i) = operateRow hs (B i) PowerSeries.X :=
    pureAction hs (B i)
  have poly (i : I) : PolynomialSolution S (action hs (A i)) :=
    impulsePolynomial hs (A i) (r i) (fun j hj => (hj (Finset.mem_singleton.mp j.property)).elim)
  obtain ⟨_,y,vals,rank,ideal⟩ := (I4R4Final.third mat S hs α ha I _ poly).1
  have val : Values (fun i => operateRow hs (B i) PowerSeries.X) α y := by
    intro i
    change HasSum (term (operateRow hs (B i) PowerSeries.X) (embed α)) (y i)
    rw [← eq i]
    exact vals i
  have zero := I4Base.impulseValue hs B α y val
  have yEq (i : I) : pureValue (B i) α = y i := by
    simpa only [Reduction.xi, map_zero,zero_add,pureValue] using congrFun zero i
  let T : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval fun i => C (β i) + X i
  let U : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval fun i => X i - C (β i)
  have ut : U.comp T = AlgHom.id K (MvPolynomial I K) := by
    ext i
    simp [T,U]
  have tu : T.comp U = AlgHom.id K (MvPolynomial I K) := by
    ext i
    simp [T,U]
  let E := AlgEquiv.ofAlgHom T U tu ut
  have ev : aeval (Reduction.xi B embed α β) = (aeval y).comp E.toAlgHom := by
    ext i
    simp [E,T,Reduction.xi, ← yEq,pureValue,embed]
  have gen : E.symm '' valueGenerators A y = pureRelations B α β := by
    have affineEq (c : I → K) (k : K) :
        E.symm (affine c k) = (∑ i, C (c i) * (X i - C (β i))) - C k := by
      change U (affine c k) = _
      simp [affine,U]
    have crit (c : I → K) : (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ↔
        (∑ i, c i • B i) ∈ polynomialRows S :=
      ⟨fun h => h impulseLabel, fun h _ => h⟩
    ext P
    constructor
    · rintro ⟨_,⟨c,h,k,hk,rfl⟩,rfl⟩
      exact ⟨c,k,(crit c).mp h,hk.trans (pureValueOfSum hs B val c).symm,affineEq c k⟩
    · rintro ⟨c,k,h,hk,rfl⟩
      exact ⟨affine c k,⟨c,(crit c).mpr h,k,hk.trans (pureValueOfSum hs B val c),rfl⟩,
        affineEq c k⟩
  dsimp only
  constructor
  · rw [JetTransport.fieldsOfEquiv E ev.symm, rank, actionRank hs A r, pureClassRank B]
  · rw [JetTransport.idealOfEquiv E ev.symm, ideal, generatorEquality hs A r vals, ← gen, ← Ideal.map_span]
    exact (Ideal.map_comap_of_equiv E.symm.toRingEquiv).symm


end I4Dispersa.Run102
