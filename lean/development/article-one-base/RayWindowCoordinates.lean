import DirectionalSupport
import OperatorSeriesRead
import AtomBandFamily

/-! Finite direction coordinates for the actual ray series in A.2. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- A ray solution is a finite linear combination of dilated integral
seeds acted on by one inverse in its original base. The coefficient
formula can use the full finite list of smooth exponents, but a nonzero
operator coefficient forces an exact power of that base. -/
theorem rayWindowCoordinates {f : Series} (zf : PowerSeries.constantCoeff f = 0)
    (ray : rayEquation f) :
    ∃ (q : ℕ), 2 ≤ q ∧ ∃ (u : q.primeFactors →₀ ℕ) (Q : Polynomial ℚ)
      (U : RowRing q.primeFactors) (I : Type) (_ : Fintype I)
      (c : I → K) (d : I → ℕ) (seed : I → IntegralSeedLabel),
      index q.primeFactors u = q ∧ Q.coeff 0 = 1 ∧
      U * (rationalOp (rationalDirection u Q) : RowRing q.primeFactors) = 1 ∧ (∀ i, 0 < d i) ∧
      (∀ a, MvPowerSeries.coeff a U ≠ 0 → ∃ k : ℕ, a = k • u ∧ index q.primeFactors a = q^k) ∧
      ∀ n : ℕ, PowerSeries.coeff n f =
        ∑ i, c i * ∑ a ∈ operatorTerms (fun _ hp => Nat.prime_of_mem_primeFactors hp) n,
          MvPowerSeries.coeff a U * PowerSeries.coeff n
            (V (index q.primeFactors a * d i) (seed i).series) := by
  obtain ⟨q,D,hq,unit,rhs⟩ := ray
  let S := q.primeFactors
  have hs : PrimeSet S := fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨u,eu⟩ := indexCovers hs (show 0 < q by omega) (Finset.Subset.refl _)
  have un : u ≠ 0 := by
    intro z
    rw [z,show index S 0 = 1 by simp [index]] at eu
    omega
  have allowed : AllowedRHS (applyOp S (alongDirection u D) f) := by
    rwa [alongDirection_action,eu]
  obtain ⟨Q,qu,inSpan⟩ := directionalAtomSpan hs u un D unit zf allowed
  let P := rationalDirection u Q
  have pu : MvPolynomial.constantCoeff (rationalOp P) = 1 := by
    change MvPolynomial.constantCoeff (rationalOp (rationalDirection u Q)) = _
    rw [rationalDirection_map,alongDirection_constant u _ un,Polynomial.coeff_map,qu,map_one]
  have inv : IsUnit (rationalOp P : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,pu]
    exact isUnit_one
  obtain ⟨v,hv⟩ := inv
  let U : RowRing S := ↑v⁻¹
  have uv : U * (rationalOp P : RowRing S) = 1 := by
    rw [← hv]
    exact v.inv_mul
  have line (a : S →₀ ℕ) (nz : MvPowerSeries.coeff a U ≠ 0) :
      ∃ k : ℕ, a = k • u ∧ index S a = q^k := by
    have inverse := uv
    rw [mul_comm,rationalDirection_map] at inverse
    obtain ⟨k,ek⟩ := inverseRow_supportedOnDirection hs u un _ (by simp [qu]) U inverse a nz
    exact ⟨k,ek,by rw [ek,indexDirectionPower,eu]⟩
  obtain ⟨A,sub,mem⟩ := Submodule.mem_span_finite_of_mem_span inSpan
  let I := A
  let g (i : I) := i.val
  have ga (i : I) : atomSolution P (g i) := sub i.property
  have inside : f ∈ Submodule.span K (Set.range g) := by
    apply (Submodule.span_mono _ : Submodule.span K (A : Set Series) ≤ _ ) mem
    intro a ha
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp inside
  choose d dp seed read using fun i => labelledIntegralAtom (ga i).2
  have action (i : I) : operateRow hs U (V (d i) (seed i).series) = g i :=
    operateRow_from_inverse hs (rationalOp P) U uv (ga i).1 (read i)
  refine ⟨q,hq,u,Q,U,I,inferInstance,c,d,seed,eu,qu,uv,dp,line,?_⟩
  intro n
  rw [← eq,map_sum]
  apply sum_congr rfl
  intro i _
  have norm : PowerSeries.constantCoeff (V (d i) (seed i).series) = 0 := by
    rw [← read i,opNormalized _ (ga i).1]
  rw [map_smul,smul_eq_mul,← action i,operateRow_read hs U norm]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [Vcompose (indexPos hs a).ne' (dp i).ne']

end ArticleI.Manuscript
