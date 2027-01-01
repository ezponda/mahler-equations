import BandReduction
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Fintype.Pigeonhole

/-! Finiteness of normalized factors and a fixed-denominator subsequence. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial UniqueFactorizationMonoid
open scoped Classical

theorem eqOfAssociatedConstantOne {S : Type} {P Q : MvPolynomial S K}
    (p : constantCoeff P = 1) (q : constantCoeff Q = 1) (same : Associated P Q) :
    P = Q := by
  obtain ⟨u,hu⟩ := same
  have du : (u : MvPolynomial S K).totalDegree ≤ (1 : MvPolynomial S K).totalDegree :=
    totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.mp u.isUnit) one_ne_zero
  have hdeg : (u : MvPolynomial S K).totalDegree = 0 := by simpa using du
  have unit := (totalDegree_eq_zero_iff_eq_C (p := (u : MvPolynomial S K))).mp hdeg
  have hvalue : (u : MvPolynomial S K).coeff 0 = 1 := by
    have e := congrArg constantCoeff hu
    simpa [map_mul,p,q,constantCoeff_eq] using e
  have scalar : (u : MvPolynomial S K) = 1 := by rw [unit,hvalue,map_one]
  simpa [scalar] using hu

/-- A fixed denominator admits only finitely many divisors with constant
term one, even though its coefficient field has infinitely many units. -/
theorem finiteNormalizedBandDivisors {S : Type} (D : MvPolynomial S K) (hD : D ≠ 0) :
    Finite {P : MvPolynomial S K // P ∣ D ∧ constantCoeff P = 1} := by
  classical
  let R := MvPolynomial S K
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let pool := (normalizedFactors D).powerset.toFinset
  have nz (p : {P : R // P ∣ D ∧ constantCoeff P = 1}) : p.val ≠ 0 := by
    intro e
    simpa [e] using p.property.2
  let encode (p : {P : R // P ∣ D ∧ constantCoeff P = 1}) : pool :=
    ⟨normalizedFactors p.val, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      ((dvd_iff_normalizedFactors_le_normalizedFactors (nz p) hD).mp p.property.1))⟩
  apply Finite.of_injective encode
  intro p q eq
  apply Subtype.ext
  exact eqOfAssociatedConstantOne p.property.2 q.property.2
    ((associated_iff_normalizedFactors_eq_normalizedFactors (nz p) (nz q)).mpr
      (congrArg Subtype.val eq))

/-- Normalize first and pass to a single subsequence on which the
reduced denominator is fixed. -/
theorem constantBandDenominatorSubsequence {S : Type}
    (D : MvPolynomial S K) (hD : D ≠ 0) (Q : ℕ → MvPolynomial S K)
    (divides : ∀ n, Q n ∣ D) (norm : ∀ n, constantCoeff (Q n) = 1) :
    ∃ (φ : ℕ → ℕ) (Q₀ : MvPolynomial S K), StrictMono φ ∧
      Q₀ ∣ D ∧ constantCoeff Q₀ = 1 ∧ ∀ n, Q (φ n) = Q₀ := by
  letI := finiteNormalizedBandDivisors D hD
  let f (n : ℕ) : {P : MvPolynomial S K // P ∣ D ∧ constantCoeff P = 1} :=
    ⟨Q n,divides n,norm n⟩
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber f
  have frequent (N : ℕ) : ∃ n > N, f n = y := by
    obtain ⟨n,hn,lt⟩ := (show (f ⁻¹' {y}).Infinite from Set.infinite_coe_iff.mp hy).exists_gt N
    exact ⟨n,lt,Set.mem_singleton_iff.mp hn⟩
  obtain ⟨φ,mono,same⟩ := Nat.exists_strictMono_subsequence frequent
  exact ⟨φ,y.val,mono,y.property.1,y.property.2,fun n => congrArg Subtype.val (same n)⟩

/-- Reduce a normalized denominator in the polynomial ring, then
restore constant term one by multiplying numerator and denominator
by the same scalar. This also covers a zero numerator. -/
theorem reducedBandFraction {S : Type} (P D : MvPolynomial S K)
    (norm : constantCoeff D = 1) :
    ∃ G A Q : MvPolynomial S K, G ≠ 0 ∧ P = G*A ∧ D = G*Q ∧
      constantCoeff Q = 1 ∧ IsRelPrime A Q := by
  classical
  let R := MvPolynomial S K
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let g := gcd P D
  obtain ⟨A₀,Q₀,hP,hD,coprime⟩ := extract_gcd P D
  change P = g*A₀ at hP
  change D = g*Q₀ at hD
  have product : constantCoeff g * constantCoeff Q₀ = 1 := by
    rw [← map_mul,← hD,norm]
  let k := constantCoeff Q₀
  have kn : k ≠ 0 := right_ne_zero_of_mul (by rw [product]; exact one_ne_zero)
  let A := C k⁻¹ * A₀
  let Q := C k⁻¹ * Q₀
  let G := g * C k
  have scalar : (C k : R) * C k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ kn,map_one]
  have aa : C k*A = A₀ := by simp only [A,← mul_assoc,scalar,one_mul]
  have qq : C k*Q = Q₀ := by simp only [Q,← mul_assoc,scalar,one_mul]
  have eqD : D = G*Q := by
    change D = (g*C k)*Q
    rw [mul_assoc,qq,← hD]
  refine ⟨G,A,Q,?_,?_,eqD,?_,?_⟩
  · intro z
    have zd : D = 0 := by rw [eqD,z,zero_mul]
    simpa [zd] using norm
  · change P = (g*C k)*A
    rw [mul_assoc,aa,← hP]
  · simp [Q,map_mul,k,kn]
  · intro f fA fQ
    apply (gcd_isUnit_iff_isRelPrime.mp coprime)
    · rw [← aa]
      exact fA.trans (dvd_mul_left _ _)
    · rw [← qq]
      exact fQ.trans (dvd_mul_left _ _)

/-- The combinations on a subsequence have a single reduced denominator
and uniformly bounded numerators. The equation used in the band
argument is preserved by cancellation in the series ring. -/
theorem fixedReducedBandRows {I S : Type} [Fintype I] (D : MvPolynomial S K)
    (norm : constantCoeff D = 1) (N : I → MvPolynomial S K) (H : ℕ)
    (bound : ∀ i, (N i).totalDegree ≤ H) (c : ℕ → I → K) (B : ℕ → MvPowerSeries S K)
    (eq : ∀ n, (D : MvPowerSeries S K) * B n =
      ((∑ i, C (c n i)*N i : MvPolynomial S K) : MvPowerSeries S K)) :
    ∃ (φ : ℕ → ℕ) (Q : MvPolynomial S K) (A : ℕ → MvPolynomial S K),
      StrictMono φ ∧ Q ∣ D ∧ constantCoeff Q = 1 ∧ ∀ n,
        (A n).totalDegree ≤ H ∧ IsRelPrime (A n) Q ∧
        (Q : MvPowerSeries S K) * B (φ n) = (A n : MvPowerSeries S K) := by
  let P (n : ℕ) : MvPolynomial S K := ∑ i, C (c n i)*N i
  have reduced (n : ℕ) := reducedBandFraction (P n) D norm
  choose g a q gn pn dq qn rp using reduced
  have dv (n : ℕ) : q n ∣ D := ⟨g n,(dq n).trans (mul_comm _ _)⟩
  have dn : D ≠ 0 := by
    intro z
    simpa [z] using norm
  obtain ⟨φ,Q,mono,divides,q0,same⟩ := constantBandDenominatorSubsequence D dn q dv qn
  refine ⟨φ,Q,a ∘ φ,mono,divides,q0,fun n => ⟨?_,same n ▸ rp (φ n),?_⟩⟩
  · exact reducedNumeratorDegree N H bound (c (φ n)) (a (φ n)) (g (φ n))
      (pn (φ n)).symm (gn (φ n))
  · rw [← same n]
    change (q (φ n) : MvPowerSeries S K) * B (φ n) = (a (φ n) : MvPowerSeries S K)
    apply mul_left_cancel₀ (fun z => gn (φ n) (MvPolynomial.coe_eq_zero_iff.mp z))
    rw [← mul_assoc,← MvPolynomial.coe_mul,← dq (φ n),← MvPolynomial.coe_mul,← pn (φ n)]
    exact eq (φ n)

end ArticleI.Manuscript
