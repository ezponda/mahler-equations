import ArticleOne.I4BaseCriterion
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

def den (S : Alphabet) (w : S → K) : MvPolynomial S K :=
  1 + ∑ p, C (-w p) * X p

theorem origin (w : S → K) : constantCoeff (den S w) = 1 := by simp [den]

theorem readW (w : S → K) (p : S) :
    (den S w).coeff (Finsupp.single p 1) = -w p := by
  rw [den,MvPolynomial.coeff_add,coeff_sum,Finset.sum_eq_single p]
  · rw [coeff_C_mul]
    simp [coeff_one,eq_comm]
  · intro q _ h
    rw [coeff_C_mul]
    simp [coeff_X,show Finsupp.single q (1:ℕ) ≠ Finsupp.single p 1 from
      fun e => h (Finsupp.single_left_injective one_ne_zero e)]
  · exact fun h => (h (mem_univ _)).elim

theorem linearDegree {w : S → K} (hw : w ≠ 0) : (den S w).totalDegree = 1 := by
  have le : (den S w).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le ?_)
    intro p _
    exact (totalDegree_mul _ _).trans (by simp)
  have nz : (den S w).totalDegree ≠ 0 := by
    intro h
    have e := totalDegree_eq_zero_iff_eq_C.mp h
    apply hw
    ext p
    have r := readW w p
    rw [e] at r
    simpa [coeff_C,eq_comm] using r.symm
  omega

theorem denPrime {w : S → K} (hw : w ≠ 0) : Prime (den S w) := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one (linearDegree hw)
  intro x h
  have u := h 0
  rw [← constantCoeff_eq,origin] at u
  exact isUnit_of_dvd_one u

theorem denSeparate {v w : S → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : den S v ∣ den S w) : v = w := by
  obtain ⟨Q,e⟩ := h
  have nz := (denPrime hw).ne_zero
  rw [e] at nz
  have d := linearDegree hw
  rw [e,totalDegree_mul_of_isDomain (denPrime hv).ne_zero (right_ne_zero_of_mul nz),
    linearDegree hv] at d
  have u := congrArg constantCoeff e
  rw [origin,map_mul,origin,one_mul] at u
  have q := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
  rw [← constantCoeff_eq,← u,map_one] at q
  rw [q,mul_one] at e
  funext p
  exact neg_injective ((readW v p).symm.trans (e ▸ readW w p))

theorem inverses {w : I → S → K} (nz : ∀ i, w i ≠ 0) (inj : Function.Injective w)
    (B : I → RowRing S) (h : ∀ i, (den S (w i) : RowRing S) * B i = 1) :
    IndependentSymbols B := by
  intro c P eq i
  let D := fun j => den S (w j)
  let E := fun j => ∏ k ∈ univ.erase j, D k
  let A := ∏ k, D k
  have split (j : I) : E j * D j = A := prod_erase_mul _ _ (mem_univ j)
  have clear : ∑ j, C (c j) * E j = A * P := by
    apply MvPolynomial.coe_injective _ _
    let L : MvPolynomial S K →+ RowRing S := ⟨⟨fun Q => (Q : RowRing S),by simp⟩,fun _ _ => MvPolynomial.coe_add _ _⟩
    change L (∑ j, C (c j) * E j) = _
    rw [map_sum,MvPolynomial.coe_mul,← eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← MvPolynomial.smul_eq_C_mul]
    change ((c j • E j : MvPolynomial S K) : RowRing S) = _
    rw [MvPolynomial.coe_smul,← split j,MvPolynomial.coe_mul,mul_smul_comm,mul_assoc]
    change _ = c j • (_ * ((den S (w j) : RowRing S) * B j))
    rw [h,mul_one]
  have dvd : D i ∣ ∑ j, C (c j) * E j := by
    rw [clear,← split i,mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [← add_sum_erase _ _ (mem_univ i)] at dvd
  have rest : D i ∣ ∑ j ∈ univ.erase i, C (c j) * E j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem D (mem_erase.mpr
      ⟨(mem_erase.mp hj).1.symm,mem_univ i⟩)) _
  have one := (dvd_add_left rest).mp dvd
  have pr : Prime (D i) := denPrime (nz i)
  rcases pr.dvd_or_dvd one with l|r
  · by_contra ne
    exact pr.not_isUnit (isUnit_of_dvd_unit l ((isUnit_iff_ne_zero.mpr ne).map C))
  · obtain ⟨j,hj,d⟩ := (pr.dvd_finsetProd_iff D).mp r
    exact ((mem_erase.mp hj).1 (inj (denSeparate (nz i) (nz j) d).symm)).elim
end I4Base
