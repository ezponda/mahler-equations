import AtomBandBridge

/-! Regular operator coordinates of the actual atoms, grouped by the
undilated integral seed after a common alphabet enlargement. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- Labels preserve conductor, order and basis column. -/
inductive IntegralSeedLabel
  | impulse
  | periodic (m : ℕ) (positive : 0 < m) (k : ℕ)
      (column : (letI : NeZero m := ⟨positive.ne'⟩; (chosenSeeds m).I))

def IntegralSeedLabel.series : IntegralSeedLabel → Series
  | .impulse => basisSeed none
  | .periodic m positive k column =>
    letI : NeZero m := ⟨positive.ne'⟩
    periodicSeed m k ((chosenSeeds m).v column)

def IntegralSeedLabel.conductor : IntegralSeedLabel → ℕ
  | .impulse => 1
  | .periodic m _ _ _ => m

theorem IntegralSeedLabel.allowed (label : IntegralSeedLabel) : AllowedRHS label.series := by
  cases label with
  | impulse => exact seedSpaceAllowed (seedMem none)
  | periodic m positive k column =>
    let : NeZero m := ⟨positive.ne'⟩
    exact ((chosenSeeds m).good k).2.1 column |>.1

theorem labelledIntegralAtom {f : Series} (atom : f ∈ integralAtoms) :
    ∃ (d : ℕ), 0 < d ∧ ∃ label : IntegralSeedLabel, f = V d label.series := by
  obtain ⟨d,hd,g,hg,shape⟩ := atom
  refine ⟨d,hd,?_⟩
  rcases shape with rfl|⟨m,hm,k,i,rfl⟩
  · exact ⟨.impulse,hg⟩
  · exact ⟨.periodic m (Nat.pos_of_ne_zero hm.out) k i,hg⟩

/-- After adjoining the primes of the seed dilations and conductors, all
atoms have regular operator rows with the same unit denominator.
Independence is proved in the actual series quotient, separately in
each seed fibre, before applying logarithmic band rank. -/
theorem atomBandFamily {S : Alphabet} (hs : PrimeSet S) {I : Type} [Fintype I]
    (extra : Alphabet) (extraPrime : PrimeSet extra) (D : MvPolynomial S ℚ) (unit : MvPolynomial.constantCoeff (rationalOp D) = 1)
    (f : I → Series) (atom : ∀ i, atomSolution D (f i))
    (indep : LinearIndependent K (rayClass ∘ f)) :
    ∃ (T : Alphabet) (ht : PrimeSet T), S ⊆ T ∧ extra ⊆ T ∧
      ∃ (Q : MvPolynomial T ℚ) (label : I → IntegralSeedLabel)
        (B : I → RowRing T) (a : I → T →₀ ℕ),
      MvPolynomial.constantCoeff (rationalOp Q) = 1 ∧
      (∀ i, (label i).conductor.primeFactors ⊆ T) ∧
      (∀ i, (rationalOp Q : RowRing T) * B i = (rayMonomial T (a i) : MvPolynomial T K)) ∧
      (∀ i, operateRow ht (B i) (label i).series = f i) ∧
      ∀ l : IntegralSeedLabel,
        LinearIndependent K (fun i : {i // label i = l} => (rayOperators T).mkQ (B i.val)) := by
  choose d dp l eq using fun i => labelledIntegralAtom (atom i).2
  let others := univ.biUnion (fun i => (d i).primeFactors ∪ (l i).conductor.primeFactors)
  let T := (S ∪ extra) ∪ others
  have sub : S ⊆ T := subset_union_left.trans subset_union_left
  have subExtra : extra ⊆ T := subset_union_right.trans subset_union_left
  have ht : PrimeSet T := by
    intro p hp
    rcases mem_union.mp hp with inside|other
    · exact (mem_union.mp inside).elim (hs p) (extraPrime p)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp other
    rcases mem_union.mp hi with h|h <;> exact Nat.prime_of_mem_primeFactors h
  have inside (i : I) : (d i).primeFactors ∪ (l i).conductor.primeFactors ⊆ T :=
    (subset_biUnion_of_mem (fun j => (d j).primeFactors ∪ (l j).conductor.primeFactors)
      (mem_univ i)).trans subset_union_right
  choose a ha using fun i => indexCovers ht (dp i) (subset_union_left.trans (inside i))
  let Q := MvPolynomial.rename (includePrime sub) D
  have renameMap : rationalOp Q = widen sub (rationalOp D) :=
    MvPolynomial.map_rename (algebraMap ℚ K) (includePrime sub) D
  have qu : MvPolynomial.constantCoeff (rationalOp Q) = 1 := by
    rw [renameMap,widen,MvPolynomial.constantCoeff_rename,unit]
  have inv : IsUnit (rationalOp Q : RowRing T) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,qu]
    exact isUnit_one
  obtain ⟨w,hw⟩ := inv
  let B (i : I) : RowRing T := ↑w⁻¹ * (rayMonomial T (a i) : MvPolynomial T K)
  have mul (i : I) : (rationalOp Q : RowRing T) * B i = (rayMonomial T (a i) : MvPolynomial T K) := by
    change (rationalOp Q : RowRing T) * (↑w⁻¹ * (rayMonomial T (a i) : MvPolynomial T K)) = _
    rw [← hw,← mul_assoc,w.mul_inv,one_mul]
  have read (i : I) : operateRow ht (B i) (l i).series = f i := by
    have qn : rationalOp Q ≠ 0 := by intro z; simp [z] at qu
    apply uniqueness ht qn ((operateRow_zeroCoeff _ _ _).trans (atom i).1.symm)
    rw [operateRow_polynomial_mul,mul,operateRow_polynomial ht _ (IntegralSeedLabel.allowed (l i)).1,
      renameMap,widenAction hs ht sub _ (atom i).1,rayMonomial,opMonomial,ha i,eq i]
  refine ⟨T,ht,sub,subExtra,Q,l,B,a,qu,fun i => subset_union_right.trans (inside i),mul,read,?_⟩
  intro label
  let J := {i // l i = label}
  have ind : LinearIndependent K (rayClass ∘ (f ∘ (Subtype.val : J → I))) :=
    (indep.comp _ Subtype.val_injective)
  exact coefficientRows_independent ht label.allowed (B ∘ (Subtype.val : J → I)) (f ∘ Subtype.val)
    (fun j => by simpa only [Function.comp_apply,j.property] using read j.val) ind

end ArticleI.Manuscript
