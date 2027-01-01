import ArticleOne.I4BaseRank
import ArticleOne.I4ContactoFaceDependent
import Mathlib.RingTheory.MvPowerSeries.Rename

noncomputable section
namespace I4Base.PrintedFace
open ArticleI I4Contacto Finset
open scoped Classical

variable {S T : Alphabet} {I : Type} [Fintype I] {f : I → Series}

/-- Expand all normalized right-hand sides together, preserving the alphabet of
each unit denominator of the scalar operator. -/
theorem effectiveData (hs : PrimeSet S) {P : Alphabet} (hp : PrimeSet P)
    (sol : ∀ i, SolutionOn S (f i)) :
    ∃ (T : Alphabet) (sub : S ⊆ T), PrimeSet T ∧ P ⊆ T ∧
      ∃ (a : ∀ i, Effective.Data T (f i)) (U : I → RowRing S),
        (∀ i, SolutionOn T (f i)) ∧
        ∀ i j, (a i).U j = ((a i).N j : RowRing T) *
          MvPowerSeries.rename (includePrime sub) (U i) := by
  let pre : ∀ i, PrefixData S (f i) := fun i => Classical.choice (preparePrefix (sol i))
  choose D L primes build using fun i => finiteExpression (rationalSeedSpace (pre i).rhs)
  let T := (S ∪ P) ∪ univ.biUnion D
  have sub : S ⊆ T := subset_union_left.trans subset_union_left
  have pad : P ⊆ T := subset_union_right.trans subset_union_left
  have ht : PrimeSet T := primeUnion (primeUnion hs hp) fun t ht => by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp ht
    exact primes i t h
  choose N eq using fun i => build i T (L i) ht
    ((subset_biUnion_of_mem D (mem_univ i)).trans subset_union_right) Subset.rfl
  have row (i : I) :
      (widen sub (pre i).Q : RowRing T) *
        MvPowerSeries.rename (includePrime sub) (pre i).U = 1 := by
    rw [widen,← MvPowerSeries.rename_coe,← map_mul,mul_comm,(pre i).inv,map_one]
  have unit (i : I) : MvPolynomial.constantCoeff (widen sub (pre i).Q) ≠ 0 := by
    simpa only [widen,MvPolynomial.constantCoeff_rename] using (pre i).unit
  have eqT (i : I) : applyOp T (widen sub (pre i).Q) (f i) = expression T (L i) (N i) :=
    (widenAction hs ht sub _ (sol i).2.1).trans (eq i)
  let a (i : I) : Effective.Data T (f i) :=
    ⟨L i,widen sub (pre i).Q,unit i,N i,eqT i,
      fun j => (N i j : RowRing T) * MvPowerSeries.rename (includePrime sub) (pre i).U,
      fun j => by rw [mul_left_comm,row i,mul_one]⟩
  refine ⟨T,sub,ht,pad,a,fun i => (pre i).U,?_,fun _ _ => rfl⟩
  intro i
  exact ⟨ht,(sol i).2.1,_,fun h => unit i (by rw [h]; simp),
    (eqT i).symm ▸ expressionAllowed ht (N i)⟩

private theorem rename_confined (sub : S ⊆ T) (U : RowRing S) {a : Expn T}
    (nz : MvPowerSeries.coeff a (MvPowerSeries.rename (includePrime sub) U) ≠ 0)
    (j : T) (out : j.val ∉ S) : a j = 0 := by
  by_contra hn
  apply nz
  apply MvPowerSeries.coeff_rename_eq_zero
  rintro ⟨b,rfl⟩
  exact hn (Finsupp.mapDomain_of_notMem_range b j (by
    rintro ⟨k,rfl⟩
    exact out k.property))

private theorem index_face (p q : T) (ne : p ≠ q) (a : Expn T)
    (zero : ∀ j, j ≠ p → j ≠ q → a j = 0) :
    index T a = p.val ^ a p * q.val ^ a q := by
  unfold index
  rw [← prod_pair ne (f := fun j : T => j.val ^ a j)]
  symm
  apply prod_subset (subset_univ _)
  intro j _ out
  rw [zero j (fun e => out (e ▸ mem_insert_self _ _))
    (fun e => out (e ▸ mem_insert_of_mem (mem_singleton_self _))),pow_zero]

/-- A coefficient of a polynomial times an inverse in the original two
variables has cofactor bounded by the largest dilation in the numerator. -/
theorem boundedCofactor (ht : PrimeSet T) {p q : T} (ne : p ≠ q)
    (sub : S ⊆ T) (pair : S ⊆ ({p.val,q.val} : Alphabet))
    (N : MvPolynomial T K) (U : RowRing S) {a : Expn T}
    (nz : MvPowerSeries.coeff a ((N : RowRing T) * MvPowerSeries.rename (includePrime sub) U) ≠ 0) :
    ∃ b ∈ N.support,
      index T a ≤ p.val ^ (a p) * q.val ^ (a q) * index T b := by
  rw [MvPowerSeries.coeff_mul] at nz
  obtain ⟨⟨b,c⟩,mem,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  have eq : b + c = a := mem_antidiagonal.mp mem
  have zero (j : T) (jp : j ≠ p) (jq : j ≠ q) : c j = 0 := by
    apply rename_confined sub U (right_ne_zero_of_mul h) j
    intro js
    rcases mem_insert.mp (pair js) with e | e
    · exact jp (Subtype.ext e)
    · exact jq (Subtype.ext (mem_singleton.mp e))
  have bn : b ∈ N.support := by
    apply MvPolynomial.mem_support_iff.mpr
    simpa only [MvPolynomial.coeff_coe] using left_ne_zero_of_mul h
  refine ⟨b,bn,?_⟩
  rw [← eq,indexAdd,index_face p q ne c zero,mul_comm (index T b)]
  simp only [Finsupp.add_apply]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (ht p p.property).pos (by omega))
    (Nat.pow_le_pow_right (ht q q.property).pos (by omega)))

/-- The first support test of the face theorem suffices for the expanded list.
There are no extra ray bases in this application. -/
theorem pairCover (ht : PrimeSet T) {p q : T} (ne : p ≠ q)
    (sub : S ⊆ T) (pair : S ⊆ ({p.val,q.val} : Alphabet))
    (a : ∀ i, Effective.Data T (f i)) (U : I → RowRing S)
    (read : ∀ i j, (a i).U j = ((a i).N j : RowRing T) *
      MvPowerSeries.rename (includePrime sub) (U i)) :
    ∃ loss : ℝ, Angles.FaceSupport (fun j : Fin 0 => j.elim0 : Fin 0 → Expn T)
      p.val q.val 1 loss 1 (Effective.support a) := by
  let C := 1 + univ.sup (fun i : I => univ.sup (fun j : (a i).L =>
    ((a i).N j).support.sup (index T)))
  have pos : 0 < (C : ℝ) := by
    exact_mod_cast (show 0 < C by unfold C; omega)
  refine ⟨Real.log C,?_⟩
  rintro t ⟨i,j,b,rfl,nz⟩
  rw [read i j] at nz
  obtain ⟨d,mem,bd⟩ := boundedCofactor ht ne sub pair ((a i).N j) (U i) nz
  have dc : index T d ≤ C := (le_sup (f := index T) mem).trans
    ((le_sup (f := fun j : (a i).L => ((a i).N j).support.sup (index T)) (mem_univ j)).trans
      ((le_sup (f := fun i : I => univ.sup (fun j : (a i).L =>
        ((a i).N j).support.sup (index T))) (mem_univ i)).trans (Nat.le_add_left _ _)))
  left
  rw [indexFactor ht b p,indexFactor ht b q,Real.exp_log pos]
  exact_mod_cast bd.trans (Nat.mul_le_mul_left _ dc)

end I4Base.PrintedFace
