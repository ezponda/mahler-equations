import ArticleOne.I4ContactoPositiveDetected
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
lemma lowMul (x : S) (n : ℕ) (D B C : MvPolynomial S K)
    (h : ∀ b : S →₀ ℕ, b x < n → B.coeff b = C.coeff b)
    (b : S →₀ ℕ) (lo : b x < n) :
    (D*B).coeff b = (D*C).coeff b := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have t : i+j=b := mem_antidiagonal.mp hij
  rw [← t,Finsupp.add_apply] at lo
  rw [h _ (show j x < n by omega)]

lemma powSilent (x : S) (n : ℕ) (P : MvPolynomial S K)
    (b : S →₀ ℕ) (lo : b x < n) : (X x^n*P).coeff b = 0 := by
  rw [X_pow_eq_monomial,coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have t : i+j=b := mem_antidiagonal.mp hij
  rw [← t,Finsupp.add_apply] at lo
  rw [coeff_monomial]
  split
  next e =>
    change Finsupp.single x n = i at e
    rw [← e,Finsupp.single_eq_same] at lo
    omega
  next => rw [zero_mul]

lemma lowPacket (x : S) (n : ℕ) (D : MvPolynomial S K) (N : L → MvPolynomial S K)
    (j : L) (b : S →₀ ℕ) (lo : b x < n) :
    ((1-X x*D)*packet x D n N j).coeff b = (N j).coeff b := by
  rw [packet,lowMul x n _ _ (sectionSum x D n * N j)
    (fun a ha => by rw [cutCoeff,ite_eq_left ha]) b lo,← mul_assoc]
  have e : (1-X x*D)*sectionSum x D n = 1-(X x*D)^n := by
    rw [mul_comm]
    unfold sectionSum
    linear_combination -geom_sum_mul (X x*D) n
  rw [e,sub_mul,one_mul,mul_pow,mul_assoc,coeff_sub,powSilent x n _ b lo,sub_zero]
theorem detectLast (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*D) (f i) = expression S L (N i))
    (li : LinearIndependent K (cl ∘ f))
    {n m : ℕ} (size : ∀ i j, degreeOf x (N i j) < n)
    (window : m + degreeOf x (1-X x*D) ≤ n)
    (w : ι → K) (nonzero : ∃ i, w i ≠ 0) :
    ∃ (j : L) (b : S →₀ ℕ), m ≤ b x ∧ b x < n ∧
      (∑ i, w i • packet x D n (N i) j).coeff b ≠ 0 := by
  by_contra! silent
  let P := 1-X x*D
  have pn : P ≠ 0 := by
    intro h
    have := congrArg MvPolynomial.constantCoeff h
    simp [P] at this
  have rat : (∑ i, w i • f i) ∈ rational := by
    apply ((functionalRank hs pn z eq).1 w).mpr
    intro j
    let B := ∑ i, w i • packet x D n (N i) j
    refine ⟨B,?_⟩
    apply MvPolynomial.ext
    intro b
    by_cases lo : b x < n
    · unfold B P
      rw [Finset.mul_sum,coeff_sum,coeff_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_smul_comm,coeff_smul,coeff_smul,lowPacket x n D (N i) j b lo]
    have left : (∑ i, w i • N i j).coeff b = 0 := by
      rw [coeff_sum]
      apply sum_eq_zero
      intro i _
      have t : (N i j).coeff b = 0 := by
        by_contra v
        exact lo ((monomial_le_degreeOf x (mem_support_iff.mpr v)).trans_lt (size i j))
      rw [coeff_smul,t,smul_zero]
    rw [left,coeff_mul]
    symm
    apply sum_eq_zero
    rintro ⟨a,c⟩ h
    have e : a+c = b := mem_antidiagonal.mp h
    change P.coeff a * B.coeff c = 0
    by_cases u : P.coeff a = 0
    · rw [u,zero_mul]
    have ax := monomial_le_degreeOf x (mem_support_iff.mpr u)
    change m + degreeOf x P ≤ n at window
    rw [← e,Finsupp.add_apply] at lo
    have v : B.coeff c = 0 := by
      by_cases ct : c x < n
      · exact silent j c (by omega) ct
      unfold B
      rw [coeff_sum]
      apply sum_eq_zero
      intro i _
      rw [coeff_smul,packet,cutCoeff,ite_eq_right ct,smul_zero]
    rw [v,mul_zero]
  obtain ⟨i,hi⟩ := nonzero
  apply hi
  apply Fintype.linearIndependent_iff.mp li w _ i
  have u : cl (∑ i, w i • f i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr rat
  simpa [map_sum,map_smul] using u

theorem uniformIncrement (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ w : ι → K, (∃ i, w i ≠ 0) →
      ∃ (g : Rot x.val) (R : RatFunc K), g^(x.val^n) = 1 ∧
        Represents R (increment (∑ i, w i • f i) g) ∧
        x.val^(n-J) ≤ max R.denom.natDegree R.num.natDegree := by
  obtain ⟨T,L,h,D,N,ht,eq,test⟩ := fixedZero hs x f sol fix
  let y := includePrime h x
  let r := degreeOf y (1-X y*D)
  let t := univ.sup (fun i => univ.sup (fun j => degreeOf y (N i j)))
  let J := t+r+cap x.val L+1
  refine ⟨J,?_⟩
  intro n hn w ne
  have size (i : ι) (j : L) : degreeOf y (N i j) < n := by
    have le : degreeOf y (N i j) ≤ t :=
      (le_sup (f := fun k => degreeOf y (N i k)) (mem_univ j)).trans
        (le_sup (f := fun u => univ.sup (fun k => degreeOf y (N u k))) (mem_univ i))
    unfold J at hn
    omega
  have win : n-r+degreeOf y (1-X y*D) ≤ n := by
    change n-r+r ≤ n
    unfold J at hn
    omega
  obtain ⟨j,b,lo,hi,nz⟩ := detectLast ht y D N f (fun i => (sol i).2.1) eq li size win w ne
  exact test n (n-J) (n-r) (by unfold J at *; omega) w j b lo hi nz
