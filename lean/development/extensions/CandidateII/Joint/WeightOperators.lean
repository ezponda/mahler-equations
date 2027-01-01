import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.PNat.Factors
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The algebra of the operators `V_n`

Article II, Section 5.3 (`core:mixed`), before Theorem 5.6: the finite combinations `∑ λ_n V_n`, `V_n f(z) = f(z^n)`,
form the monoid algebra of the positive integers under multiplication; this is the polynomial ring
`K[V_p : p prime]`; it acts faithfully on `zK⟦z⟧`.

* `polynomialEquiv`: the isomorphism from the monoid algebra to the polynomial ring in the primes. `polynomialEquiv_V`:
  it sends `V_n` to the monomial of the factorization of `n`. `polynomialEquiv_prime`: it sends `V_p` to the variable `p`.
* `act`: the action on `K⟦z⟧`; `act_faithful`: it is faithful on `zK⟦z⟧`.
* `V_twenty_five`: `V_25 = V_5²`.

The proofs of Theorem 5.6 use only that the ring is a domain (`CandidateII.Mixed.instIsDomain`). No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Operators

/-- Unique factorization: the positive integers under multiplication are the free commutative monoid on the
primes. -/
def primeExponents : ℕ+ ≃* Multiplicative (Nat.Primes →₀ ℕ) where
  toFun n := Multiplicative.ofAdd (Multiset.toFinsupp (PNat.factorMultiset n))
  invFun f := PrimeMultiset.prod (Multiset.toFinsupp.symm f.toAdd)
  left_inv n := (congrArg PrimeMultiset.prod (Multiset.toFinsupp.symm_apply_apply (PNat.factorMultiset n))).trans
    (PNat.prod_factorMultiset n)
  right_inv f := congrArg Multiplicative.ofAdd
    ((congrArg Multiset.toFinsupp (PrimeMultiset.factorMultiset_prod _)).trans
      (Multiset.toFinsupp.apply_symm_apply f.toAdd))
  map_mul' m n := congrArg Multiplicative.ofAdd
    ((congrArg Multiset.toFinsupp (PNat.factorMultiset_mul m n)).trans (map_add Multiset.toFinsupp _ _))

variable (K : Type) [Field K]

/-- The operator `V_n` in the monoid algebra. -/
def V : ℕ+ →* MonoidAlgebra K ℕ+ := MonoidAlgebra.of K ℕ+

/-- The monoid algebra of the positive integers is the polynomial ring `K[V_p : p prime]`. -/
def polynomialEquiv : MonoidAlgebra K ℕ+ ≃ₐ[K] MvPolynomial Nat.Primes K :=
  (MonoidAlgebra.domCongr K K primeExponents).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K (Nat.Primes →₀ ℕ)).symm

theorem polynomialEquiv_V (n : ℕ+) : polynomialEquiv K (V K n) =
    MvPolynomial.monomial (Multiset.toFinsupp (PNat.factorMultiset n)) 1 := by
  change (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K (Nat.Primes →₀ ℕ)).symm
    (MonoidAlgebra.domCongr K K primeExponents (MonoidAlgebra.single n 1)) = _
  rw [MonoidAlgebra.domCongr_single, AlgEquiv.symm_apply_eq]
  exact (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single (R := K) (A := K) (M := Nat.Primes →₀ ℕ)
    (Multiset.toFinsupp (PNat.factorMultiset n)) 1).symm

theorem polynomialEquiv_prime (p : Nat.Primes) : polynomialEquiv K (V K (p : ℕ+)) = MvPolynomial.X p := by
  rw [polynomialEquiv_V, PNat.factorMultiset_ofPrime]
  exact congrArg (fun e => MvPolynomial.monomial e (1 : K)) (Multiset.toFinsupp_singleton p)

theorem V_twenty_five : V K 25 = V K 5 ^ 2 := by
  rw [← map_pow]
  rfl

/-- `V_n f(z) = f(z^n)`. -/
def dilation : ℕ+ →* Module.End K (PowerSeries K) where
  toFun n := (PowerSeries.expand (n : ℕ) n.ne_zero).toLinearMap
  map_one' := LinearMap.ext fun f => PowerSeries.expand_one_apply f
  map_mul' m n := LinearMap.ext fun f => PowerSeries.expand_mul (m : ℕ) m.ne_zero (n : ℕ) n.ne_zero f

/-- The action of the monoid algebra on `K⟦z⟧`. -/
def act : MonoidAlgebra K ℕ+ →ₐ[K] Module.End K (PowerSeries K) := MonoidAlgebra.lift K _ ℕ+ (dilation K)

theorem act_V (n : ℕ+) (f : PowerSeries K) : act K (V K n) f = PowerSeries.expand (n : ℕ) n.ne_zero f :=
  LinearMap.congr_fun (MonoidAlgebra.lift_of (dilation K) n) f

/-- `∑ λ_n V_n` sends `z` to `∑ λ_n z^n`. -/
theorem coeff_act_X (P : MonoidAlgebra K ℕ+) (n : ℕ+) :
    PowerSeries.coeff (n : ℕ) (act K P PowerSeries.X) = P.coeff n := by
  have h (a : ℕ+) : PowerSeries.coeff (n : ℕ) ((P.coeff a • dilation K a) PowerSeries.X) =
      if n = a then P.coeff a else 0 := by
    change PowerSeries.coeff (n : ℕ) (P.coeff a • PowerSeries.expand (a : ℕ) a.ne_zero (PowerSeries.X : PowerSeries K)) = _
    rw [PowerSeries.expand_X, map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases e : n = a
    · simp [e]
    · rw [ite_eq_right e, ite_eq_right fun h => e (PNat.coe_injective h), mul_zero]
  rw [act, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, map_sum,
    Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hn).symm

/-- The action on `zK⟦z⟧` is faithful. -/
theorem act_faithful {P P' : MonoidAlgebra K ℕ+}
    (h : ∀ f : PowerSeries K, PowerSeries.constantCoeff f = 0 → act K P f = act K P' f) : P = P' := by
  ext n
  rw [← coeff_act_X, ← coeff_act_X, h PowerSeries.X PowerSeries.constantCoeff_X]

end CandidateII.Joint.Operators
