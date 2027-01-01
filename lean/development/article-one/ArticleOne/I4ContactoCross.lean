import ArticleOne.I4ContactoZeroElim
import Exact.PositiveStep
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι] {h d : ℕ}

def budget (h : ℕ) (P : GermPoly ι) := ∀ b, shortZ h (P.coeff b)
omit [Fintype ι] in
lemma derivBudget {P : GermPoly ι} (a : budget h P) (i : ι) : budget h (pderiv i P) := by
  intro b
  rw [coeff_pderiv,← Nat.cast_succ,mul_comm,← nsmul_eq_mul]
  apply finiteShort
  intro n hn
  rw [map_nsmul,shortVanish (a _) hn,smul_zero]

theorem zeroCross (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ h : ℕ, h+h < x.val^(n-J) →
      ∀ (d : ℕ) (P : GermPoly ι), limited (d+1) P → budget h P →
      ∀ m ∈ topSet (d+1) P, ∃ g : Rot x.val, g^(x.val^n) = 1 ∧ crossTwist g f P m ≠ 0 := by
  obtain ⟨J,row⟩ := noInvariantRow hs x f sol fix li
  refine ⟨J,?_⟩
  intro n hn h width d P bd pr m hm
  obtain ⟨mem,t⟩ := mem_filter.mp hm
  have ne : m ≠ 0 := by intro e; simp [e] at t
  have nz := mem_support_iff.mp mem
  by_contra! silent
  let a := P.coeff m
  have constant (r : ℕ) (Q : GermPoly ι) (lim : limited r Q) (b : budget h Q)
      (inv : ∀ g : Rot x.val, g^(x.val^n) = 1 →
        C a * twist g f Q = C (rotate g a) * Q) : Q = C (Q.coeff 0) := by
    induction r generalizing Q with
    | zero => exact limitedConstant lim
    | succ r ih =>
      have derEq (i : ι) (g : Rot x.val) (e : g^(x.val^n) = 1) :
          C a * twist g f (pderiv i Q) = C (rotate g a) * pderiv i Q := by
        have v := congrArg (pderiv i) (inv g e)
        rwa [pderiv_C_mul,pderiv_C_mul,twistDeriv] at v
      let A := fun i => (pderiv i Q).coeff 0
      have der (i : ι) : pderiv i Q = C (A i) :=
        ih _ (limitedDeriv lim i) (derivBudget b i) (derEq i)
      have z := row n hn h width a (Q.coeff 0) A nz (pr m) (b 0)
        (fun i => derivBudget b i 0) (by
          intro g e
          have k (i : ι) : a * rotate g (A i) = A i * rotate g a := by
            have v := derEq i g e
            rw [der i,twistC,← map_mul,← map_mul] at v
            exact (C_injective _ _ v).trans (mul_comm _ _)
          refine ⟨k,?_⟩
          have v := congrArg (fun R : GermPoly ι => R.coeff 0) (inv g e)
          rw [coeff_C_mul,coeff_C_mul,affineTwist g f der] at v
          simp_rw [← k,mul_assoc,← Finset.mul_sum]
          unfold A
          linear_combination v)
      apply zeroPartials
      intro i
      rw [der i,z i,map_zero]
  have c := constant _ P bd pr (fun g e => sub_eq_zero.mp (silent g e))
  apply nz
  conv => lhs; rw [c]
  rw [coeff_C,ite_eq_right (Ne.symm ne)]
