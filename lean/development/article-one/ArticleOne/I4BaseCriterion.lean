import ArticleOne.I4BaseLink
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

omit [Fintype I] in
theorem regularCombination {B : I → RowRing S} (reg : ∀ i, RegularOperator S (B i))
    (c : I → K) (s : Finset I) : RegularOperator S (∑ i ∈ s, c i • B i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N,D,d,b⟩ := reg i
    obtain ⟨M,E,e,a⟩ := ih
    refine ⟨E*(c i • N)+D*M,D*E,by rw [map_mul,d,e,one_mul],?_⟩
    rw [Finset.sum_insert hi,MvPolynomial.coe_add,MvPolynomial.coe_mul,
      MvPolynomial.coe_mul,MvPolynomial.coe_mul,MvPolynomial.coe_smul,
      mul_add,mul_assoc _ _ (∑ j ∈ s, c j • B j),a,mul_comm (D : RowRing S),
      mul_assoc,mul_smul_comm,b]

theorem rationalSymbol (hs : PrimeSet S) {B : RowRing S} (reg : RegularOperator S B)
    (rat : operateRow hs B PowerSeries.X ∈ rational) :
    ∃ P : MvPolynomial S K, B = (P : RowRing S) := by
  obtain ⟨D,N,u,e⟩ := cleared hs reg rfl
  have nz : D ≠ 0 := fun h => u (by rw [h]; simp)
  let L : Labels := {none}
  let j : L := ⟨none,by simp [L]⟩
  have eq : applyOp S D (operateRow hs B PowerSeries.X) =
      expression S L (fun _ => N) := by
    rw [e,expression,Finset.sum_eq_single j]
    · change _ = applyOp S N (basisSeed none)
      rw [basisSeed,seedSequence,impulseSeed]
    · intro k _ h
      exact (h (Subtype.ext (Finset.mem_singleton.mp k.property))).elim
    · exact fun h => (h (Finset.mem_univ j)).elim
  obtain ⟨P,h⟩ := (scalarRational hs nz (operateRow_zeroCoeff _ _ _) eq).mp rat j
  refine ⟨P,?_⟩
  have r : operateRow hs B PowerSeries.X = operateRow hs (P : RowRing S) PowerSeries.X := by
    apply uniqueness hs nz ((operateRow_zeroCoeff _ _ _).trans (operateRow_zeroCoeff _ _ _).symm)
    rw [e,h,opMul hs _ _ (by simp),operateRow_polynomial hs P (by simp)]
  ext a
  rw [← impulseOperator_read hs,← impulseOperator_read hs,r]

theorem classIndependent (hs : PrimeSet S) {B : I → RowRing S}
    (reg : ∀ i, RegularOperator S (B i)) (ind : IndependentSymbols B) :
    LinearIndependent K (cl ∘ (fun i => operateRow hs (B i) PowerSeries.X)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c z
  have h : cl (operatorSeries hs PowerSeries.X (∑ i, c i • B i)) = 0 := by
    simp only [map_sum,map_smul]
    exact z
  obtain ⟨P,e⟩ := rationalSymbol hs (regularCombination reg c Finset.univ)
    ((Submodule.Quotient.mk_eq_zero rational).mp h)
  exact ind c P e

theorem sparseIff : SparseIndependence ↔ A3 := by
  refine ⟨third,?_⟩
  intro a T ht x hx J inst B reg ind y v
  let g := fun j => operateRow ht (B j) PowerSeries.X
  have p : ∀ j, NormalizedPure T (g j) :=
    fun j => ⟨operateRow_zeroCoeff _ _ _,cleared ht (reg j) rfl⟩
  obtain ⟨_,u,w,_,eq⟩ := pureIff.mpr a T ht x hx J g p
  have e : u = y := funext fun j => (w j).unique (v j)
  subst u
  rw [generatorsTrivial v (classIndependent ht reg ind)] at eq
  apply algebraicIndependent_iff.mpr
  intro P hp
  have k : P ∈ RingHom.ker (MvPolynomial.aeval y : MvPolynomial J K →ₐ[K] ℂ).toRingHom :=
    RingHom.mem_ker.mpr hp
  rwa [eq,Ideal.mem_bot] at k

end I4Base
