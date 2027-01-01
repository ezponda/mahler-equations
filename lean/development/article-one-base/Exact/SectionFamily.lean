import Exact.LeastSection
import Exact.Invariants
import Exact.FunctionalRank

/-! A least common denominator in the original prime alphabet, with
normalization along the entire section hyperplane. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {T S : Alphabet} {ι : Type} [Fintype ι] {L : Labels}

theorem simultaneousSections (ht : PrimeSet T) (x : T) {P : MvPolynomial T K}
    (nz : P ≠ 0) {A : ι → L → MvPolynomial T K} {f : ι → Series}
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp T P (f i) = expression T L (A i))
    (fix : ∀ i, f i ∈ fixedMod x.val) :
    ∃ (D : MvPolynomial T K) (N : ι → L → MvPolynomial T K),
      D ∣ P ∧ X x ∣ 1-D ∧ (∀ i, applyOp T D (f i) = expression T L (N i)) ∧
      ∀ B, (∀ i j, D ∣ B*N i j) → D ∣ B := by
  choose B b using fun i => commonSectionMultiplier (X x)
    (fixedCongruences ht x nz (hz i) (eq i) (fix i))
  have red (s : Finset ι) : X x ∣ 1-∏ i ∈ s, B i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,show 1-B i*(∏ j ∈ s, B j) =
        (1-B i)+B i*(1-∏ j ∈ s, B j) by ring]
      exact dvd_add (b i).1 (dvd_mul_of_dvd_right ih _)
  obtain ⟨D,U,e,sec,d,least⟩ := leastSection x nz (fun z : ι × L => A z.1 z.2)
    ⟨_,red Finset.univ,fun z => ((b z.1).2 z.2).trans
      (mul_dvd_mul_right (Finset.dvd_prod_of_mem B (Finset.mem_univ _)) _)⟩
  have du (i : ι) (j : L) : U ∣ A i j := d (i,j)
  choose N a using du
  have nu := right_ne_zero_of_mul (e ▸ nz : D*U ≠ 0)
  refine ⟨D,N,⟨U,e⟩,sec,fun i => ?_,fun Q h => least Q ?_⟩
  · apply uniqueness ht nu ((opNormalized D (hz i)).trans (expressionAllowed ht _).1.symm)
    rw [← opMul ht _ _ (hz i),mul_comm U D,← e,eq,expressionAction ht]
    exact congrArg (expression T L) (funext (a i))
  rintro ⟨i,j⟩
  change P ∣ Q * A i j
  rw [e,a,mul_left_comm Q,mul_comm D U]
  exact mul_dvd_mul_left U (h i j)

theorem sectionFamily (hs : PrimeSet S) (x : S) {f : ι → Series}
    (hf : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val) :
    ∃ (T : Alphabet) (L : Labels) (h : S ⊆ T) (D : MvPolynomial S K)
      (N : ι → L → MvPolynomial T K), PrimeSet T ∧ X x ∣ 1-D ∧
      (∀ i, applyOp T (widen h D) (f i) = expression T L (N i)) ∧
      ∀ B, (∀ i j, widen h D ∣ B*N i j) → widen h D ∣ B := by
  obtain ⟨T,L,h,P,A,ht,hp,eq⟩ := familyExpression hs hf
  have nz : P ≠ 0 := fun e => hp (by rw [e,map_zero])
  obtain ⟨D,N,d,g,a,b⟩ := simultaneousSections ht (includePrime h x)
    (widenNe h nz) (fun i => (hf i).2.1) eq fix
  obtain ⟨Q,q,_⟩ := divisorDescent h nz d
  rw [← q] at g a b
  refine ⟨T,L,h,Q,N,ht,?_,a,b⟩
  apply (widenDvd h _ _).mp
  rw [map_sub,map_one]
  simpa only [widen,rename_X] using g

theorem sectionPositive (x : S) {D : MvPolynomial S K} (sec : X x ∣ 1-D) :
    constantCoeff D = 1 ∧ ∀ a ∈ D.support, a ≠ 0 → 0 < a x := by
  obtain ⟨U,u⟩ := sec
  have e : D = 1-X x*U := by rw [← u,sub_sub_cancel]
  rw [e]
  refine ⟨by simp,fun a h ne => ?_⟩
  by_contra! na
  apply mem_support_iff.mp h
  rw [coeff_sub,coeff_one,coeff_X_mul']
  simp [Ne.symm ne,Finsupp.mem_support_iff,Nat.eq_zero_of_le_zero na]
end ArticleI
