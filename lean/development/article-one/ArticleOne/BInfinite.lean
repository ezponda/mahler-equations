import ArticleOne.BCorollary
noncomputable section
namespace I6B
open ArticleI I4Base.Valuation MvPolynomial
open scoped Classical
abbrev PrimeExponent := {v : ℕ →₀ ℕ // v ≠ 0 ∧ ∀ p ∈ v.support, Nat.Prime p}

def primeValue (α : K) (v : PrimeExponent) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    embed (v.val.prod fun p e => (n.factorization p : K)^e) * (embed α)^n

theorem all_prime_monomials {α : K} (ha : InDisc α) :
    AlgebraicIndependent K (primeValue α) := by
  apply algebraicIndependent_of_finite_type
  intro t ft
  let _ := ft.fintype
  let S := Finset.univ.biUnion (fun i : t => i.val.val.support)
  have hs : PrimeSet S := by
    intro p hp
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hp
    exact i.val.property.2 p h
  have sub (i : t) (p : ℕ) (h : p ∈ i.val.val.support) : p ∈ S :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let v : t → S →₀ ℕ := fun i => i.val.val.subtypeDomain (· ∈ S)
  have out (i : t) (p : ℕ) (h : p ∉ S) : i.val.val p = 0 :=
    Finsupp.notMem_support_iff.mp (fun e => h (sub i p e))
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply Subtype.ext
    apply Finsupp.ext
    intro p
    by_cases h : p ∈ S
    · exact DFunLike.congr_fun e ⟨p,h⟩
    rw [out i p h,out j p h]
  have nz (i : t) : v i ≠ 0 := by
    intro e
    apply i.val.property.1
    apply Finsupp.ext
    intro p
    by_cases h : p ∈ S
    · exact DFunLike.congr_fun e ⟨p,h⟩
    exact out i p h
  have eq (i : t) : primeValue α i.val =
      valuationValue (monomial (v i) (1 : K)) (embed α) := by
    apply tsum_congr
    intro n
    rw [eval_monomial,one_mul]
    have H := Finsupp.prod_subtypeDomain_index (p := (· ∈ S))
      (h := fun p e => (n.factorization p : K)^e) (sub i)
    simp only [v,H]
  simp_rw [eq]
  exact monomials_all hs ha v inj nz
end I6B
