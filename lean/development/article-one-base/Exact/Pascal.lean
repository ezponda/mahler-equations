import Exact.Convergence

noncomputable section
namespace ArticleI
open PowerSeries

theorem Vexpand {d : ℕ} (hd : d ≠ 0) (f : Series) : V d f = expand d hd f := by
  ext n
  rw [V,coeff_mk,coeff_expand]

theorem Vcompose {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (f : Series) :
    V d (V e f) = V (d*e) f := by
  rw [Vexpand hd,Vexpand he,Vexpand (mul_ne_zero hd he),expand_mul]

theorem Vsum {d : ℕ} (hd : 0 < d) {f : Series} {z y : ℂ} :
    HasSum (term (V d f) z) y ↔ HasSum (term f (z^d)) y := by
  have inj : Function.Injective (fun i : ℕ => d*i) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  have zero : ∀ i ∉ Set.range (fun j => d*j), term (V d f) z i = 0 := by
    intro i hi
    have nd : ¬d ∣ i := fun ⟨j,h⟩ => hi ⟨j,h.symm⟩
    simp [term,V,nd]
  have eq : term (V d f) z ∘ (fun j => d*j) = term f (z^d) := by
    funext j
    simp [term,V, Nat.mul_div_cancel_left _ hd,pow_mul]
  rw [← inj.hasSum_iff zero,eq]

theorem Vone (f : Series) : V 1 f = f := by simp [Vexpand one_ne_zero]

theorem VX {d : ℕ} (hd : d ≠ 0) : V d X = ((Polynomial.X ^ d : Polynomial K) : Series) := by
  rw [Vexpand hd,expand_X,Polynomial.coe_pow,Polynomial.coe_X]

theorem opSub {S : Alphabet} (P Q : MvPolynomial S K) (f : Series) :
    applyOp S (P-Q) f = applyOp S P f - applyOp S Q f := by
  classical
  let t := P.support ∪ Q.support
  have eq (R : MvPolynomial S K) (h : R.support ⊆ t) :
      applyOp S R f = ∑ a ∈ t, R.coeff a • V (index S a) f := by
    apply Finset.sum_subset h
    intro i _ hi
    simp [MvPolynomial.notMem_support_iff.mp hi]
  have h : (P-Q).support ⊆ t := by
    intro i hi
    by_contra ht
    simp only [t,Finset.mem_union,not_or] at ht
    apply MvPolynomial.mem_support_iff.mp hi
    rw [MvPolynomial.coeff_sub,MvPolynomial.notMem_support_iff.mp ht.1,
      MvPolynomial.notMem_support_iff.mp ht.2,sub_zero]
  rw [eq _ h,eq P Finset.subset_union_left,eq Q Finset.subset_union_right]
  simp [MvPolynomial.coeff_sub,sub_smul,Finset.sum_sub_distrib]

theorem opMonomial {S : Alphabet} (a : S →₀ ℕ) (f : Series) :
    applyOp S (MvPolynomial.monomial a 1) f = V (index S a) f := by
  classical
  simp [applyOp,MvPolynomial.support_monomial,MvPolynomial.coeff_monomial]

theorem opVar {S : Alphabet} (p : S) (f : Series) :
    applyOp S (MvPolynomial.X p) f = V p.val f := by
  change applyOp S (MvPolynomial.monomial (Finsupp.single p 1) 1) f = _
  rw [opMonomial,index,Finset.prod_eq_single p]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

theorem opOne {S : Alphabet} (f : Series) : applyOp S 1 f = f := by
  change applyOp S (MvPolynomial.monomial 0 1) f = _
  rw [opMonomial]
  simp [index,Vone]

abbrev pair : Alphabet := {2,3}

theorem primePair : PrimeSet pair := by
  intro p hp
  simp [pair] at hp
  rcases hp with rfl|rfl <;> decide

def pascalOperator : MvPolynomial pair K :=
  1 - MvPolynomial.X (⟨2,by simp [pair]⟩ : ↥pair) - MvPolynomial.X (⟨3,by simp [pair]⟩ : ↥pair)

theorem pascalOperatorNe : pascalOperator ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.aeval (fun _ : ↥pair => (0 : K))) h
  simp [pascalOperator] at e

theorem pascalAction (f : Series) :
    applyOp pair pascalOperator f = f - V 2 f - V 3 f := by
  rw [pascalOperator,opSub,opSub,opOne,opVar,opVar]

theorem pascalTranslate {G : Series} (h : Pascal G) {d : ℕ} (hd : 0 < d) :
    V d G - V (d*2) G - V (d*3) G = V d X := by
  have e := congrArg (fun f => expand d hd.ne' f) h.2
  rw [map_sub,map_sub,← Vexpand,← Vexpand,← Vexpand,← Vexpand,
    Vcompose hd.ne' (by decide : 2 ≠ 0),Vcompose hd.ne' (by decide : 3 ≠ 0)] at e
  exact e

theorem pascalSolution {G : Series} (h : Pascal G) {d : ℕ} (hd : 0 < d) :
    SolutionOn pair (V d G) := by
  refine ⟨primePair,?_,pascalOperator,pascalOperatorNe,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,V,coeff_mk]
    simp [coeff_zero_eq_constantCoeff_apply,h.1]
  · rw [pascalAction,Vcompose (by decide : 2 ≠ 0) hd.ne',
      Vcompose (by decide : 3 ≠ 0) hd.ne',Nat.mul_comm 2 d,Nat.mul_comm 3 d,
      pascalTranslate h hd]
    refine ⟨?_,Polynomial.X ^ d,1,?_,?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply,V,coeff_mk]
      simp [coeff_X]
    · simp [Represents,VX hd.ne']
    · intro w hw
      simp at hw

def pascalCoeff (n : ℕ) : K :=
  (if n = 1 then 1 else 0) +
  (if 0 < n ∧ 2 ∣ n then pascalCoeff (n/2) else 0) +
  (if 0 < n ∧ 3 ∣ n then pascalCoeff (n/3) else 0)
termination_by n
decreasing_by all_goals apply Nat.div_lt_self <;> omega

def G : Series := PowerSeries.mk pascalCoeff

theorem pascalG : Pascal G := by
  have hz : pascalCoeff 0 = 0 := by rw [pascalCoeff]; simp
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply,G,coeff_mk,hz]
  · apply PowerSeries.ext
    intro n
    simp only [G,map_sub,V,coeff_mk,coeff_X]
    by_cases h : n = 0
    · simp [h,hz]
    · rw [pascalCoeff]
      simp only [Nat.pos_of_ne_zero h,true_and]
      ring

theorem pascalUnique {f : Series} (h : Pascal f) : f = G := by
  apply uniqueness primePair pascalOperatorNe (h.1.trans pascalG.1.symm)
  rw [pascalAction,pascalAction,h.2,pascalG.2]
end ArticleI
