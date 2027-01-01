import BandGrading
import BandDenominators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Recover the ray subspace after dividing by an entire ray factor. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

private theorem rayFactorIsUnit (S : Alphabet) (u : S →₀ ℕ) (nz : u ≠ 0)
    (d : Polynomial K) (unit : d.coeff 0 = 1) :
    IsUnit ((Polynomial.aeval (rayMonomial S u) d : MvPolynomial S K) : RowRing S) := by
  classical
  let D : MvPolynomial S K := Polynomial.aeval (rayMonomial S u) d
  let c : MvPolynomial S K →ₐ[K] K := MvPolynomial.aeval (fun _ => 0)
  have read (F : MvPolynomial S K) : c F = constantCoeff F := by
    simp [c]
  have zero : c (rayMonomial S u) = 0 := by
    rw [read,rayMonomial,constantCoeff_monomial]
    simp [nz]
  have norm : MvPowerSeries.constantCoeff (D : RowRing S) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe,
      ← constantCoeff_eq,← read]
    change c (Polynomial.aeval (rayMonomial S u) d) = 1
    rw [← Polynomial.aeval_algHom_apply,zero]
    simpa [Polynomial.aeval_def,Polynomial.eval₂_at_apply] using unit
  exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [norm]; exact isUnit_one)

/-- An arbitrary polynomial numerator over a single normalized ray
factor is a sum of monomial-shifted ray fractions. -/
theorem rayNumeratorMem (S : Alphabet) (u : S →₀ ℕ) (nz : u ≠ 0)
    (d : Polynomial K) (unit : d.coeff 0 = 1) (P : MvPolynomial S K)
    (B : RowRing S)
    (identity : ((Polynomial.aeval (rayMonomial S u) d : MvPolynomial S K) : RowRing S)
      * B = (P : RowRing S)) : B ∈ rayOperators S := by
  classical
  let D : MvPolynomial S K := Polynomial.aeval (rayMonomial S u) d
  obtain ⟨v,hv⟩ : IsUnit (D : RowRing S) :=
    rayFactorIsUnit S u nz d unit
  change (D : RowRing S)*B = (P : RowRing S) at identity
  rw [← hv] at identity
  let Q (a : S →₀ ℕ) : RowRing S := ((monomial a 1 : MvPolynomial S K) : RowRing S) * ↑v⁻¹
  have ray (a : S →₀ ℕ) : rayOperator S (Q a) := by
    refine ⟨u,a,1,d,nz,unit,?_⟩
    change (D : RowRing S)*Q a =
      ((monomial a 1 * (Polynomial.aeval (rayMonomial S u) 1) : MvPolynomial S K) : RowRing S)
    rw [← hv]
    simp [Q,mul_comm (v : RowRing S)]
  have split : B = ∑ a ∈ P.support, P.coeff a • Q a := by
    have readP : (P : RowRing S) =
        ∑ a ∈ P.support, ((monomial a (P.coeff a) : MvPolynomial S K) : RowRing S) := by
      exact (congrArg (fun F : MvPolynomial S K => (F : RowRing S)) P.as_sum).trans
        (map_sum MvPolynomial.coeToMvPowerSeries.ringHom _ _)
    calc
      B = (P : RowRing S) * ↑v⁻¹ := by
        rw [← identity,mul_comm (v : RowRing S),mul_assoc]
        simp
      _ = _ := by
        rw [readP,sum_mul]
        apply sum_congr rfl
        intro a _
        have term : monomial a (P.coeff a) = C (P.coeff a) * monomial a 1 := by
          rw [C_mul_monomial,mul_one]
        rw [term,MvPolynomial.coe_mul,MvPolynomial.coe_C]
        simp [Q,MvPowerSeries.smul_eq_C_mul,mul_assoc]
  rw [split]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (ray a)))

/-- The binomial quotient reduces to the ray subspace once each
component is divisible by the complementary full factors. -/
theorem wholeRayFactorsMem {J : Type} [Fintype J] (S : Alphabet)
    (D U : MvPolynomial S K) (B : RowRing S) (norm : constantCoeff D = 1)
    (E F N : J → MvPolynomial S K) (u : J → (S →₀ ℕ)) (d : J → Polynomial K)
    (nonzero : ∀ j, u j ≠ 0) (unit : ∀ j, (d j).coeff 0 = 1)
    (factor : ∀ j, D = F j * Polynomial.aeval (rayMonomial S (u j)) (d j))
    (divide : ∀ j, E j = F j * N j)
    (identity : (D : RowRing S)*B =
      ((D*U+∑ j, E j : MvPolynomial S K) : RowRing S)) :
    B ∈ rayOperators S := by
  let Q (j : J) : MvPolynomial S K := Polynomial.aeval (rayMonomial S (u j)) (d j)
  have ex (j : J) : ∃ v : (RowRing S)ˣ, (v : RowRing S) = (Q j : RowRing S) :=
    rayFactorIsUnit S (u j) (nonzero j) (d j) (unit j)
  choose v hv using ex
  let term (j : J) : RowRing S := ↑((v j)⁻¹) * (N j : RowRing S)
  have exactRay (j : J) : (Q j : RowRing S)*term j = (N j : RowRing S) := by
    change (Q j : RowRing S) * ((↑((v j)⁻¹) : RowRing S) * (N j : RowRing S)) = (N j : RowRing S)
    rw [← hv j,← mul_assoc]
    simp
  have membership (j : J) : term j ∈ rayOperators S :=
    rayNumeratorMem S (u j) (nonzero j) (d j) (unit j) (N j) (term j) (exactRay j)
  have scale (j : J) : (D : RowRing S)*term j = (E j : RowRing S) := by
    have e : D = F j * Q j := factor j
    rw [e,MvPolynomial.coe_mul,mul_assoc,exactRay,← MvPolynomial.coe_mul,← divide]
  have span : B = (U : RowRing S)+∑ j, term j := by
    have dn : (D : RowRing S) ≠ 0 := by
      intro z
      have z' := MvPolynomial.coe_eq_zero_iff.mp z
      simp [z'] at norm
    apply mul_left_cancel₀ dn
    rw [identity,mul_add,mul_sum]
    change MvPolynomial.coeToMvPowerSeries.ringHom (D*U+∑ j, E j) =
      (D : RowRing S)*U + ∑ j, (D : RowRing S)*term j
    simp only [map_add,map_mul,map_sum,scale]
    rfl
  rw [span]
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨U,rfl⟩))
    (Submodule.sum_mem _ (fun j _ => membership j))

/-- Pairwise relatively prime ray factors may be kept with their full
multiplicities. Each group can exempt one direction, and a group with
no exceptional direction contributes a polynomial. -/
theorem binomialBandMembership {I J : Type} [Fintype I] [Fintype J]
    (S : Alphabet) [Nonempty (↥S)] (u : I → S →₀ ℕ) (d : I → Polynomial K)
    (nonzero : ∀ i, u i ≠ 0) (unit : ∀ i, (d i).coeff 0 = 1)
    (D U : MvPolynomial S K) (B : RowRing S) (norm : constantCoeff D = 1)
    (product : D = ∏ i, (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K))
    (coprime : Pairwise fun i j => IsRelPrime
      (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K)
      (Polynomial.aeval (rayMonomial S (u j)) (d j) : MvPolynomial S K))
    (E : J → MvPolynomial S K) (exception : J → Option I)
    (divides : ∀ j i, some i ≠ exception j →
      (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K) ∣ E j)
    (identity : (D : RowRing S)*B =
      ((D*U+∑ j, E j : MvPolynomial S K) : RowRing S)) : B ∈ rayOperators S := by
  classical
  let Q (i : I) : MvPolynomial S K := Polynomial.aeval (rayMonomial S (u i)) (d i)
  have pick (j : J) : ∃ (v : S →₀ ℕ) (p : Polynomial K) (F N : MvPolynomial S K),
      v ≠ 0 ∧ p.coeff 0 = 1 ∧ D = F * Polynomial.aeval (rayMonomial S v) p ∧ E j = F*N := by
    cases ex : exception j with
    | none =>
      have full : D ∣ E j := by
        rw [product]
        exact Fintype.prod_dvd_of_isRelPrime coprime (fun i => divides j i (by simp [ex]))
      obtain ⟨N,hN⟩ := full
      obtain ⟨p⟩ := ‹Nonempty (↥S)›
      refine ⟨Finsupp.single p 1,1,D,N,?_,by simp,by simp,hN⟩
      intro z
      have e := congrArg (fun x : S →₀ ℕ => x p) z
      simp at e
    | some i =>
      let F := ∏ k ∈ univ.erase i, Q k
      have fdiv : F ∣ E j := by
        apply Finset.prod_dvd_of_isRelPrime (fun _ _ _ _ ne => coprime ne)
        intro k hk
        exact divides j k (fun same => (mem_erase.mp hk).1 (Option.some.inj (same.trans ex)))
      obtain ⟨N,hN⟩ := fdiv
      exact ⟨u i,d i,F,N,nonzero i,unit i,product.trans
        (prod_erase_mul univ Q (mem_univ i)).symm,hN⟩
  choose v p F N vn pn factor divide using pick
  exact wholeRayFactorsMem S D U B norm E F N v p vn pn factor divide identity

end ArticleI.Manuscript
