import ArticleIFrozen

noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript
open scoped Classical
variable {S T : Alphabet} {f : Series}

def PolynomialSolution (S : Alphabet) (f : Series) : Prop :=
  PrimeSet S ∧ PowerSeries.constantCoeff f = 0 ∧
  ∃ P : MvPolynomial S K, P ≠ 0 ∧ ∃ R : Polynomial K, applyOp S P f = (R : Series)

theorem solution (h : PolynomialSolution S f) : SolutionOn S f := by
  obtain ⟨hs,hz,P,hp,R,e⟩ := h
  refine ⟨hs,hz,P,hp,opNormalized P hz,R,1,⟨by simp,by simpa using e⟩,?_⟩
  simp [Cyclotomic]

def extra (R : Polynomial K) : Alphabet := R.support.biUnion Nat.primeFactors

theorem encode (ht : PrimeSet T) (R : Polynomial K)
    (hz : PowerSeries.constantCoeff (R : Series) = 0) (sub : extra R ⊆ T) :
    ∃ A : MvPolynomial T K, applyOp T A PowerSeries.X = (R : Series) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe] at hz
  have pos (d : ℕ) (hd : d ∈ R.support) : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    exact Polynomial.mem_support_iff.mp hd hz)
  choose a ha using fun d (hd : d ∈ R.support) =>
    indexCovers ht (pos d hd) ((Finset.subset_biUnion_of_mem Nat.primeFactors hd).trans sub)
  let A (d : ℕ) : MvPolynomial T K := if h : d ∈ R.support then
    MvPolynomial.C (R.coeff d) * MvPolynomial.monomial (a d h) 1 else 0
  let act : MvPolynomial T K →+ Series :=
    ⟨⟨fun P => applyOp T P PowerSeries.X,opZero _⟩,fun _ _ => opAdd _ _ _⟩
  let inc : Polynomial K →+ Series :=
    ⟨⟨fun P => (P : Series),by simp⟩,fun _ _ => Polynomial.coe_add _ _⟩
  refine ⟨∑ d ∈ R.support, A d,?_⟩
  change act _ = inc R
  conv => rhs; rw [R.as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change applyOp T (A d) PowerSeries.X = ((Polynomial.C _ * Polynomial.X ^ d : Polynomial K) : Series)
  unfold A
  rw [dite_eq_left hd,opMul ht _ _ (by simp),opC,opMonomial,ha d hd,VX (pos d hd).ne',
    PowerSeries.smul_eq_C_mul,Polynomial.coe_mul,Polynomial.coe_C]

theorem singleSeed (ht : PrimeSet T) (hz : PowerSeries.constantCoeff f = 0)
    {P A : MvPolynomial T K} (hp : P ≠ 0)
    (e : applyOp T P f = applyOp T A PowerSeries.X) :
    RegularOperator T (profile T 1 f) ∧ f = operateRow ht (profile T 1 f) PowerSeries.X := by
  have one : PrimitiveIndex T 1 := ⟨by decide,fun p => (ht p p.property).not_dvd_one⟩
  have eq : (P : RowRing T) * profile T 1 f = (A : RowRing T) := by
    rw [← rowAction ht one,e,← operateRow_polynomial ht A (by simp)]
    ext a
    rw [profileCoeff,mul_one,impulseOperator_read]
  obtain ⟨D,u,N,h⟩ := localMultiplier (P := P) (A := A) ⟨_,eq.symm⟩
  constructor
  · refine ⟨N,D,u,?_⟩
    have nz : (P : RowRing T) ≠ 0 := fun h0 => hp (MvPolynomial.coe_injective _ _ (by simpa using h0))
    apply mul_left_cancel₀ nz
    rw [mul_left_comm,eq,← MvPolynomial.coe_mul,← MvPolynomial.coe_mul,h]
  · apply uniqueness ht hp (hz.trans (operateRow_zeroCoeff _ _ _).symm)
    rw [operateRow_polynomial_mul,eq,operateRow_polynomial ht A (by simp),e]

variable {I : Type} [Fintype I] {g : I → Series}

theorem enlarge (hs : PrimeSet S) (h : ∀ i, PolynomialSolution S (g i)) :
    ∃ T : Alphabet, S ⊆ T ∧ ∃ ht : PrimeSet T, ∀ i,
      RegularOperator T (profile T 1 (g i)) ∧
      g i = operateRow ht (profile T 1 (g i)) PowerSeries.X := by
  choose P hp R e using fun i => (h i).2.2
  let T := S ∪ Finset.univ.biUnion (fun i => extra (R i))
  have sub : S ⊆ T := Finset.subset_union_left
  have ht : PrimeSet T := by
    apply primeUnion hs
    intro p hmem
    obtain ⟨i,_,u⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨d,_,v⟩ := Finset.mem_biUnion.mp u
    exact (Nat.mem_primeFactors.mp v).1
  refine ⟨T,sub,ht,fun i => ?_⟩
  have z := (h i).2.1
  obtain ⟨A,a⟩ := encode ht (R i) (by rw [← e i,opNormalized _ z])
    ((Finset.subset_biUnion_of_mem (fun j => extra (R j)) (Finset.mem_univ i)).trans
      Finset.subset_union_right)
  exact singleSeed ht z (widenNe sub (hp i)) ((widenAction hs ht sub _ z).trans ((e i).trans a.symm))

theorem cleared (ht : PrimeSet T) {B : RowRing T} (reg : RegularOperator T B)
    (e : f = operateRow ht B PowerSeries.X) :
    ∃ D N : MvPolynomial T K, D.coeff 0 ≠ 0 ∧
      applyOp T D f = applyOp T N PowerSeries.X := by
  obtain ⟨N,D,u,h⟩ := reg
  exact ⟨D,N,by rw [← MvPolynomial.constantCoeff_eq,u]; exact one_ne_zero,
    by rw [e,operateRow_polynomial_mul,h,operateRow_polynomial ht N (by simp)]⟩

end I4Base
