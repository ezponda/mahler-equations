import BandDenominators
import BandRationalDerivative
import Mathlib.RingTheory.Localization.FractionRing

/-! Reduction at an irreducible factor of the fixed band denominator. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

private theorem factorNotDvdCoordinate {S : Type} (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0) (p : S) : ¬ P ∣ X p := by
  rintro ⟨Q,eq⟩
  have pn : P ≠ 0 := irr.ne_zero
  have qn : Q ≠ 0 := by
    intro hn
    have := eq.trans (by rw [hn,mul_zero])
    exact X_ne_zero p this
  have deg : P.totalDegree + Q.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain pn qn,← eq,totalDegree_X]
  have dp : P.totalDegree ≠ 0 := by
    intro z
    apply irr.not_isUnit
    rw [(totalDegree_eq_zero_iff_eq_C (p := P)).mp z]
    apply IsUnit.map C
    exact isUnit_iff_ne_zero.mpr (by simpa [constantCoeff_eq] using regular)
  have cq : constantCoeff Q = 0 := by
    have e := congrArg constantCoeff eq
    have prod : constantCoeff P * constantCoeff Q = 0 := by simpa using e.symm
    exact (mul_eq_zero.mp prod).resolve_left regular
  have dq : Q.totalDegree ≠ 0 := by
    intro z
    apply qn
    rw [(totalDegree_eq_zero_iff_eq_C (p := Q)).mp z]
    simp [← constantCoeff_eq,cq]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The factor quotient really is a field after localization, and all
operator coordinates give nonzero elements of that field. -/
theorem bandFactorField (S : Alphabet) (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : S → Fˣ),
      (RingHom.ker (aeval (fun p => (x p : F)) : MvPolynomial S K →ₐ[K] F).toRingHom =
        Ideal.span {P}) ∧ ∀ y : F, ∃ N D : MvPolynomial S K,
          aeval (fun p => (x p : F)) D ≠ 0 ∧
          y = aeval (fun p => (x p : F)) N / aeval (fun p => (x p : F)) D := by
  let R := MvPolynomial S K
  let J : Ideal R := Ideal.span {P}
  letI : J.IsPrime :=
    ((Ideal.span_singleton_prime irr.ne_zero).mpr (irreducible_iff_prime.mp irr))
  letI : CommRing (R ⧸ J) := Ideal.Quotient.commRing J
  let F := FractionRing (R ⧸ J)
  let q : R →+* F := (algebraMap (R ⧸ J) F).comp (Ideal.Quotient.mk J)
  letI : Algebra K F := (q.comp (algebraMap K R)).toAlgebra
  let f : R →ₐ[K] F := ⟨q,fun _ => rfl⟩
  have ker (A : R) : f A = 0 ↔ P ∣ A := by
    change algebraMap (R ⧸ J) F (Ideal.Quotient.mk J A) = 0 ↔ P ∣ A
    rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ J) F),
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  let x (p : S) : Fˣ := Units.mk0 (f (X p))
    (fun z => factorNotDvdCoordinate P irr regular p ((ker _).mp z))
  have feq : f = aeval (fun p => (x p : F)) := aeval_unique f
  refine ⟨F,inferInstance,inferInstance,x,?_,?_⟩
  · rw [← feq]
    ext A
    exact (ker A).trans Ideal.mem_span_singleton.symm
  · intro y
    obtain ⟨a,b,bn,e⟩ := IsFractionRing.div_surjective (R ⧸ J) y
    obtain ⟨N,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨D,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← feq]
    refine ⟨N,D,?_,e.symm⟩
    exact (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ J) F)).mpr
      (nonZeroDivisors.ne_zero bn)


/-- If the reduced numerator and denominator are coprime, the numerator
survives reduction at every irreducible factor of the denominator. -/
theorem bandNumeratorSurvives {S : Type} {F : Type} [Field F] [Algebra K F]
    (f : MvPolynomial S K →ₐ[K] F) (P A D : MvPolynomial S K)
    (factor : P ∣ D) (irr : Irreducible P) (reduced : IsRelPrime A D)
    (ker : RingHom.ker f.toRingHom = Ideal.span {P}) : f A ≠ 0 := by
  intro z
  have h : A ∈ RingHom.ker f.toRingHom := z
  rw [ker,Ideal.mem_span_singleton] at h
  exact irr.not_isUnit (reduced h factor)

/-- The nonbinomial quotient argument consumes the separated-monomial
estimate with the constant denominator one. This is the exact
divisibility contradiction after factoring the groups. -/
theorem separatedBandSumNotDvd (separation : SeparatedMonomials)
    (S : Alphabet) (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0) (terms : 3 ≤ P.support.card)
    (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T ≥ T₀,
      ∀ a : Fin k → (S →₀ ℕ),
      (∀ i j, i ≠ j → δ*T ≤ exponentDistance (fun p => (a i p : ℤ)) (fun p => (a j p : ℤ))) →
      ∀ N : Fin k → MvPolynomial S K,
      (∀ i, (N i).totalDegree ≤ ε*T ∧ ¬ P ∣ N i) →
      ¬ P ∣ ∑ i, monomial (a i) 1 * N i := by
  obtain ⟨F,field,algebra,x,ker,_⟩ := bandFactorField S P irr regular
  let f : MvPolynomial S K →ₐ[K] F := aeval (fun p => (x p : F))
  obtain ⟨ε,T₀,he,hT,inequality⟩ := separation S P irr regular terms F x ker k hk δ hδ
  refine ⟨ε,T₀,he,hT,fun T large a gap N cap dvd => ?_⟩
  have check (i : Fin k) : (N i).totalDegree ≤ ε*T ∧
      ((1 : MvPolynomial S K).totalDegree : ℝ) ≤ ε*T ∧ f (N i) ≠ 0 ∧ f 1 ≠ 0 := by
    refine ⟨(cap i).1,?_,?_,by simp [f]⟩
    · simpa using (mul_nonneg he.le (hT.le.trans large))
    · intro z
      have inside : N i ∈ RingHom.ker f.toRingHom := z
      rw [show RingHom.ker f.toRingHom = Ideal.span {P} from ker,Ideal.mem_span_singleton] at inside
      exact (cap i).2 inside
  have zero : ∑ i, f (monomial (a i) 1 * N i) = 0 := by
    rw [← map_sum]
    change (∑ i, monomial (a i) 1 * N i) ∈ RingHom.ker f.toRingHom
    rw [show RingHom.ker f.toRingHom = Ideal.span {P} from ker,Ideal.mem_span_singleton]
    exact dvd
  have bad := inequality T large (fun i p => (a i p : ℤ)) gap N (fun _ => 1) check
  apply bad
  simpa only [f,map_mul,map_one,div_one,aeval_monomial,zpow_natCast,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),one_mul,mul_comm] using zero

/-- The derivative degree bound holds in the actual fraction field of
the irreducible-factor quotient, with no rational representation
premise on the derivatives of the generators. -/
theorem bandFactorDerivativeDegree (S : Alphabet) (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : S → Fˣ),
      (RingHom.ker (aeval (fun p => (x p : F)) : MvPolynomial S K →ₐ[K] F).toRingHom =
        Ideal.span {P}) ∧ ∀ D : Derivation K F F, ∃ C : ℕ, ∀ H y,
          BandRationalDegree (fun p => (x p : F)) H y →
          BandRationalDegree (fun p => (x p : F)) (2*H+C) (D y) := by
  obtain ⟨F,field,algebra,x,ker,rep⟩ := bandFactorField S P irr regular
  refine ⟨F,field,algebra,x,ker,fun D => ?_⟩
  exact derivativeDegreeOfRationalCoordinates (fun p => (x p : F)) D (fun p => rep (D (x p)))

end ArticleI.Manuscript
