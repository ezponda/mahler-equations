import Exact.Prefix

/-! A common polynomial denominator and equality of both ranks for any
finite family. With common denominator P, the coordinate A/P modulo
polynomials is represented by A modulo (P). -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem commonOperator (hs : PrimeSet S) {f : ι → Series} (hf : ∀ i, SolutionOn S (f i)) :
    ∃ P : MvPolynomial S K, MvPolynomial.constantCoeff P ≠ 0 ∧
      ∀ i, AllowedRHS (applyOp S P (f i)) := by
  have one (i : ι) : ∃ P : MvPolynomial S K, MvPolynomial.constantCoeff P ≠ 0 ∧
      AllowedRHS (applyOp S P (f i)) := by
    obtain ⟨a⟩ := preparePrefix (hf i)
    exact ⟨a.Q,a.unit,a.rhs⟩
  choose Q q using one
  refine ⟨∏ i, Q i,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).1)
  intro i
  obtain ⟨D,e⟩ := Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
  rw [e,mul_comm,opMul hs _ _ (hf i).2.1]
  exact allowedOp hs _ (q i).2

theorem familyExpression (hs : PrimeSet S) {f : ι → Series} (hf : ∀ i, SolutionOn S (f i)) :
    ∃ (T : Alphabet) (L : Labels) (h : S ⊆ T) (P : MvPolynomial S K)
      (A : ι → L → MvPolynomial T K), PrimeSet T ∧ MvPolynomial.constantCoeff P ≠ 0 ∧
      ∀ i, applyOp T (widen h P) (f i) = expression T L (A i) := by
  obtain ⟨P,hp,r⟩ := commonOperator hs hf
  choose D B b using fun i => finiteExpression (rationalSeedSpace (r i))
  let T := S ∪ Finset.univ.biUnion D
  let L := Finset.univ.biUnion B
  have h : S ⊆ T := Finset.subset_union_left
  have ht : PrimeSet T := by
    apply primeUnion hs
    intro p hp
    obtain ⟨i,_,u⟩ := Finset.mem_biUnion.mp hp
    exact (b i).1 p u
  choose A a using fun i => (b i).2 T L ht
    ((Finset.subset_biUnion_of_mem D (Finset.mem_univ i)).trans Finset.subset_union_right)
    (Finset.subset_biUnion_of_mem B (Finset.mem_univ i))
  exact ⟨T,L,h,P,A,ht,hp,fun i => (widenAction hs ht h P (hf i).2.1).trans (a i)⟩

theorem combinedExpression (hs : PrimeSet S) (A : ι → L → MvPolynomial S K) (c : ι → K) :
    ∑ i, c i • expression S L (A i) = expression S L (fun j => ∑ i, c i • A i j) := by
  have e (j : L) : ∑ i, c i • applyOp S (A i j) (basisSeed j.val) =
      applyOp S (∑ i, c i • A i j) (basisSeed j.val) := by
    let add : MvPolynomial S K →+ Series :=
      ⟨⟨fun P => applyOp S P (basisSeed j.val),opZero _⟩,fun _ _ => opAdd _ _ _⟩
    change _ = add _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = applyOp S _ _
    rw [MvPolynomial.smul_eq_C_mul,opMul hs _ _ (basisZero _),opC]
  simp only [expression,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => e j)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
def residues (P : MvPolynomial S K) (A : ι → L → MvPolynomial S K) :=
  fun i j => Ideal.Quotient.mkₐ K (Ideal.span {P}) (A i j)

def operatorRank (P : MvPolynomial S K) (A : ι → L → MvPolynomial S K) :=
  Module.finrank K (Submodule.span K (Set.range (residues P A)))

theorem functionalRank (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    {A : ι → L → MvPolynomial S K} {f : ι → Series}
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (e : ∀ i, applyOp S P (f i) = expression S L (A i)) :
    (∀ c : ι → K, (∑ i, c i • f i) ∈ rational ↔ ∀ j, P ∣ ∑ i, c i • A i j) ∧
    classRank f = operatorRank P A := by
  have crit (c : ι → K) : (∑ i, c i • f i) ∈ rational ↔ ∀ j, P ∣ ∑ i, c i • A i j := by
    obtain ⟨l,a⟩ := opLinear hs P
    apply scalarRational hs hp (A:=fun j => ∑ i, c i • A i j)
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sum]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,hz]
    · simp only [← a,map_sum,map_smul]
      simpa only [a,e] using combinedExpression hs A c
  refine ⟨crit,?_⟩
  let G := Fintype.linearCombination K (cl ∘ f)
  let H := Fintype.linearCombination K (residues P A)
  have ker : G.ker = H.ker := by
    ext c
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    have g : G c = cl (∑ i, c i • f i) := by
      simp only [G,Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
    rw [g,cl,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,crit,funext_iff]
    apply forall_congr'
    intro j
    have t : H c j = Ideal.Quotient.mk (Ideal.span {P}) (∑ i, c i • A i j) := by
      change H c j = Ideal.Quotient.mkₐ K (Ideal.span {P}) _
      simp [H,Fintype.linearCombination_apply,residues,Finset.sum_apply]
    rw [t,Pi.zero_apply,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rw [classRank,operatorRank,← Fintype.range_linearCombination,← Fintype.range_linearCombination]
  have k := G.finrank_range_add_finrank_ker
  rw [ker,← H.finrank_range_add_finrank_ker] at k
  exact Nat.add_right_cancel k
end ArticleI
