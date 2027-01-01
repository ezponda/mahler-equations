import Bridge
import ArticleOne.I4BaseOperators

/-!
Corollary 8.3 on the normal-form input itself. The common denominator
need not be minimal. We also check the characterization of a denominator
of a reduced entry. Hence it suffices to supply the reduced fractions
and any normalized common multiple of their denominators.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open scoped Classical

namespace BetaI.Symbols
noncomputable section

variable {S : Alphabet} {I E : Type} [Fintype I] [Field E] [NumberField E] {L : Labels}

/-- Equality of row series rather than equality of presentations. -/
theorem clear_of_dvd {r : RowRing S} {d n D : MvPolynomial S K}
    (eq : (d : RowRing S) * r = n) (div : d ∣ D) :
    ∃ b : MvPolynomial S K, (D : RowRing S) * r = b := by
  obtain ⟨w,rfl⟩ := div
  refine ⟨w*n,?_⟩
  rw [mul_comm d, MvPolynomial.coe_mul, mul_assoc, eq, MvPolynomial.coe_mul]

theorem clears_iff {r : RowRing S} {d n D : MvPolynomial S K}
    (eq : (d : RowRing S) * r = n) (red : IsRelPrime d n) :
    (∃ b : MvPolynomial S K, (D : RowRing S) * r = b) ↔ d ∣ D := by
  refine ⟨?_,clear_of_dvd eq⟩
  rintro ⟨b,hb⟩
  apply red.dvd_of_dvd_mul_right
  refine ⟨b,MvPolynomial.coe_injective S K ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq, ← hb, mul_left_comm]

/-- Every realization, with no supplied solution proof and no support
bound on the numerator. The rows use a single finite union of labels. -/
theorem atPlace (hs : PrimeSet S) (A : I → L → RowRing S)
    (D : MvPolynomial S K) (unit : MvPolynomial.constantCoeff D = 1)
    (clears : ∀ i j, ∃ b : MvPolynomial S K, (D : RowRing S) * A i j = b)
    (hd : Bridge.dim D.support ≤ 2) {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ (fun i => action hs (A i)) α := by
  choose N eq using clears
  have dn : D ≠ 0 := by intro e; simp [e] at unit
  let a : ∀ i, Effective.Data S (action hs (A i)) :=
    fun i => ⟨L, D, by rw [unit]; exact one_ne_zero, N i,
      action_clear hs (A i) D (N i) (eq i), A i, eq i⟩
  have sol (i : I) : SolutionOn S (action hs (A i)) := by
    refine ⟨hs,action_zero hs (A i),D,dn,?_⟩
    rw [action_clear hs (A i) D (N i) (eq i)]
    exact expressionAllowed hs (N i)
  obtain ⟨p,q,hp,hq,h⟩ := Bridge.twoRays hs _ hd
  obtain ⟨C,hC,hcone⟩ := Denominator.supportOfDenominator a (fun _ => h)
  exact TwoBases.coneLocalAtPlace hs sol v φ nz lt hp hq hC a hcone

/-- Only the common-multiple part of the LCM specification is used. -/
theorem ofFractions (hs : PrimeSet S) (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (D : MvPolynomial S K) (unit : MvPolynomial.constantCoeff D = 1)
    (div : ∀ i j, den i j ∣ D)
    (hd : Bridge.dim D.support ≤ 2) {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FaceLocalBound φ (fun i => action hs (A i)) α :=
  atPlace hs A D unit (fun i j => clear_of_dvd (eq i j) (div i j)) hd v φ nz lt

end
end BetaI.Symbols
