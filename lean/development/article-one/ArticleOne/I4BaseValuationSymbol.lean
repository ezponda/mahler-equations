import ArticleOne.I4BaseValuationBinomial
import ArticleOne.I4BaseValuationGenerating
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace I4Base.Valuation
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet}

def evaluationRow : MvPolynomial S K →ₗ[K] RowRing S where
  toFun P := fun a => eval (fun p => (a p : K)) P
  map_add' P Q := by
    ext1 a
    exact map_add (eval fun p => (a p : K)) P Q
  map_smul' c P := by
    ext1 a
    exact map_smul (aeval fun p => (a p : K)) c P

theorem evaluationRow_binomial (k : S →₀ ℕ) :
    evaluationRow (binomialProduct k) = binomialRow k := by
  ext1 a
  exact binomialProduct_eval a k

def valuationSymbol : MvPolynomial S K →ₗ[K] RowRing S where
  toFun P := (geometricDenominator S : RowRing S) * evaluationRow P
  map_add' P Q := by rw [map_add,mul_add]
  map_smul' c P := by simp

theorem symbol_mul_geometric (P : MvPolynomial S K) :
    valuationSymbol P * geometricRow S = evaluationRow P := by
  change ((geometricDenominator S : RowRing S) * evaluationRow P) * geometricRow S = _
  rw [mul_comm _ (evaluationRow P), mul_assoc, geometricDenominator_clear,mul_one]

theorem valuationSymbol_binomial (k : S →₀ ℕ) :
    valuationSymbol (binomialProduct k) = operatorMonomial k := by
  change (geometricDenominator S : RowRing S) * evaluationRow (binomialProduct k) = _
  rw [evaluationRow_binomial,binomialRow_generate,mul_left_comm,geometricDenominator_clear,mul_one]

theorem evaluationRow_constant (c : K) :
    evaluationRow (C c : MvPolynomial S K) = c • geometricRow S := by
  ext1 a
  change eval (fun p : S => (a p : K)) (C c) = c * 1
  simp

private theorem regularPolynomial (Q : MvPolynomial S K) : RegularOperator S (Q : RowRing S) :=
  ⟨Q,1,by simp,by simp⟩

private def regularRows (S : Alphabet) : Subalgebra K (RowRing S) where
  carrier := {B | RegularOperator S B}
  zero_mem' := by simpa using regularPolynomial (0 : MvPolynomial S K)
  one_mem' := by simpa using regularPolynomial (1 : MvPolynomial S K)
  algebraMap_mem' c := by simpa [MvPowerSeries.algebraMap_apply] using regularPolynomial (C c : MvPolynomial S K)
  add_mem' := by
    rintro B A ⟨N,D,d,h⟩ ⟨M,E,e,g⟩
    refine ⟨E*N+D*M,D*E,by simp [d,e],?_⟩
    change ((D*E : MvPolynomial S K) : RowRing S) * (B+A) = _
    simp only [MvPolynomial.coe_mul,MvPolynomial.coe_add]
    calc
      _ = (E : RowRing S) * ((D : RowRing S)*B) +
          (D : RowRing S)*((E : RowRing S)*A) := by ring
      _ = _ := by rw [h,g]
  mul_mem' := by
    rintro B A ⟨N,D,d,h⟩ ⟨M,E,e,g⟩
    refine ⟨N*M,D*E,by simp [d,e],?_⟩
    change ((D*E : MvPolynomial S K) : RowRing S) * (B*A) = _
    simp only [MvPolynomial.coe_mul]
    rw [mul_mul_mul_comm,h,g]

theorem valuationSymbol_regular (P : MvPolynomial S K) : RegularOperator S (valuationSymbol P) := by
  let R := (regularRows S).toSubmodule
  have coord (p : S) : binomialCoordinate p ∈ regularRows S := by
    refine ⟨X p,1-X p,by simp,?_⟩
    change MvPolynomial.coeToMvPowerSeries.ringHom (1-X p) * binomialCoordinate p = ((X p : MvPolynomial S K) : RowRing S)
    rw [map_sub,map_one,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X]
    exact binomialCoordinate_clear p
  have mon (a : S →₀ ℕ) : valuationSymbol (binomialProduct a) ∈ R := by
    rw [valuationSymbol_binomial]
    exact (regularRows S).prod_mem (fun p _ => (regularRows S).pow_mem (coord p) _)
  have span : Submodule.span K (Set.range (@binomialProduct S)) ≤ R.comap valuationSymbol := by
    rw [Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact mon a
  exact span (binomialProduct_span.symm ▸ (Submodule.mem_top : P ∈ (⊤ : Submodule K _)))

theorem valuationProfile_row (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (P : MvPolynomial S K) :
    profile S y (valuationSeries P) = evaluationRow P := by
  ext1 a
  exact valuationProfile hs hy P a

theorem valuationSeries_action (hs : PrimeSet S) (P : MvPolynomial S K) :
    valuationSeries P = operateRow hs (valuationSymbol P) (basisSeed (some SeedBox.conductorOne)) := by
  apply profileExt hs
  · rw [valuationSeries_constantCoeff,operateRow_zeroCoeff]
  intro y hy
  rw [valuationProfile_row hs hy, operateRow_profile hs _ _ hy]
  have geo : profile S y (basisSeed (some SeedBox.conductorOne)) = geometricRow S := by
    ext1 a
    rw [profileCoeff,SeedBox.conductorOneSeed,ite_eq_right (Nat.mul_ne_zero (indexPos hs a).ne' hy.1.ne')]
    rfl
  rw [geo,symbol_mul_geometric]

theorem geometricPolynomial_coeff (Q : MvPolynomial S K) (a : S →₀ ℕ)
    (h : ∀ t ∈ Q.support, t ≤ a) :
    MvPowerSeries.coeff a ((Q : RowRing S) * geometricRow S) = ∑ t ∈ Q.support, Q.coeff t := by
  have terms : (Q : RowRing S) =
      ∑ t ∈ Q.support, MvPowerSeries.monomial t (Q.coeff t) := by
    conv_lhs => rw [Q.as_sum]
    change MvPolynomial.coeToMvPowerSeries.ringHom (∑ t ∈ Q.support, monomial t (Q.coeff t)) = _
    rw [map_sum]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_monomial]
  rw [terms,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [MvPowerSeries.coeff_monomial_mul,ite_eq_left (h t ht)]
  simp [geometricRow,MvPowerSeries.coeff_apply]

theorem valuationSymbol_polynomial (P : MvPolynomial S K) :
    valuationSymbol P ∈ Operators.polynomialRows S ↔ ∃ c : K, P = C c := by
  constructor
  · intro hp
    obtain ⟨Q,hQ⟩ := Operators.mem_polynomialRows.mp hp
    let N := Q.support.sup Finsupp.degree
    let c := ∑ t ∈ Q.support, Q.coeff t
    let tail : Set K := Set.range fun n : ℕ => ((N+n : ℕ) : K)
    have inf : tail.Infinite := Set.infinite_range_of_injective (fun m n h => by
      exact Nat.add_left_cancel (by exact_mod_cast h : N + m = N + n))
    refine ⟨c,MvPolynomial.funext_set (fun _ => tail) (fun _ => inf) ?_⟩
    intro x hx
    choose n hn using fun p => hx p (Set.mem_univ p)
    let a : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => N+n p)
    have a_read (p : S) : a p = N+n p := by simp [a]
    have eq : x = fun p => (a p : K) := by
      funext p
      rw [← hn p,a_read]
    rw [eq,eval_C]
    change MvPowerSeries.coeff a (evaluationRow P) = c
    rw [← symbol_mul_geometric, ← hQ]
    apply geometricPolynomial_coeff
    intro t ht p
    have le : t.degree ≤ N := Finset.le_sup (f := Finsupp.degree) ht
    rw [a_read]
    exact (Finsupp.le_degree p t).trans (le.trans (Nat.le_add_right _ _))
  · rintro ⟨c,rfl⟩
    apply Operators.mem_polynomialRows.mpr
    refine ⟨C c,?_⟩
    change ((C c : MvPolynomial S K) : RowRing S) = _ * evaluationRow (C c)
    rw [evaluationRow_constant,mul_smul_comm,geometricDenominator_clear]
    simp [Algebra.smul_def,MvPowerSeries.algebraMap_apply]

end I4Base.Valuation
