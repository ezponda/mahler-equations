import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseBox
import ArticleOne.I4BaseDispersa
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

theorem boundarySymbols {N : S → ℕ} {w : S → K} (nz : ∀ p, w p ≠ 0)
    (a : I → S →₀ ℕ) (inj : Function.Injective a) (box : ∀ i p, a i p < N p)
    (edge : ∀ i, ∃ p, a i p + 1 = N p)
    (B : I → RowRing S)
    (eq : ∀ i, (den S w : RowRing S) * B i = (monomial (a i) (1:K) : MvPolynomial S K)) :
    IndependentSymbols B := by
  intro c P h i
  let Q : MvPolynomial S K := ∑ j, monomial (a j) (c j)
  have dvd : den S w ∣ Q := by
    refine ⟨P,MvPolynomial.coe_injective _ _ ?_⟩
    let L : MvPolynomial S K →+ RowRing S :=
      ⟨⟨fun R => (R : RowRing S),by simp⟩,fun _ _ => MvPolynomial.coe_add _ _⟩
    change L (∑ j, monomial (a j) (c j)) = _
    rw [map_sum,MvPolynomial.coe_mul,← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm,eq,← MvPolynomial.coe_smul]
    change ((monomial (a j) (c j) : MvPolynomial S K) : RowRing S) = _
    rw [← map_smul,smul_eq_mul,mul_one]
  have sub (m : S →₀ ℕ) (hm : m ∈ Q.support) : ∃ j, a j = m := by
    rw [mem_support_iff] at hm
    unfold Q at hm
    rw [coeff_sum] at hm
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hm
    exact ⟨j,by by_contra e; simp [coeff_monomial,e] at hj⟩
  have zero := boundaryFree nz (N := N) (P := Q)
    (fun m hm => by obtain ⟨j,rfl⟩ := sub m hm; exact box j)
    (fun m hm => by obtain ⟨j,rfl⟩ := sub m hm; exact edge j) dvd
  have r : Q.coeff (a i) = 0 := by rw [zero]; simp
  unfold Q at r
  rw [coeff_sum,Finset.sum_eq_single_of_mem i (mem_univ i)
    (fun j _ ne => by simp [coeff_monomial,inj.ne ne])] at r
  simpa [coeff_monomial] using r

theorem boundaryValues [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    {N : S → ℕ} {w : S → K} (nz : ∀ p, w p ≠ 0)
    (a : I → S →₀ ℕ) (inj : Function.Injective a) (box : ∀ i p, a i p < N p)
    (edge : ∀ i, ∃ p, a i p + 1 = N p)
    (f : Series) (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S (den S w) f = PowerSeries.X)
    (x : K) (hx : InDisc x) :
    ∃ y : I → ℂ, (∀ i, HasSum (term f (embed x ^ index S (a i))) (y i)) ∧
      AlgebraicIndependent K y := by
  let M := fun i => monomial (a i) (1:K)
  let g := fun i => applyOp S (M i) f
  let B := fun i => profile S 1 (g i)
  have u : den S w ≠ 0 := fun h => by simpa [h] using origin w
  have eq (i : I) : applyOp S (den S w) (g i) = applyOp S (M i) PowerSeries.X := by
    unfold g
    rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z,e]
  have b (i : I) : RegularOperator S (B i) ∧ g i = operateRow hs (B i) PowerSeries.X :=
    singleSeed hs (opNormalized _ z) u (eq i)
  have r (i : I) : (den S w : RowRing S) * B i = (M i : RowRing S) := by
    have h := eq i
    rw [(b i).2,operateRow_polynomial_mul,← operateRow_polynomial hs (M i) (by simp)] at h
    ext d
    rw [← impulseOperator_read hs,h,impulseOperator_read]
  obtain ⟨_,y,v,_⟩ := arith S hs x hx I g
    (fun i => ⟨_,_,by rw [← constantCoeff_eq,origin]; exact one_ne_zero,eq i⟩)
  refine ⟨y,?_,?_⟩
  · intro i
    apply (Vsum (indexPos hs (a i))).mp
    simpa only [g,M,opMonomial] using v i
  · apply (sparseIff.mpr (ofDispersa arith).2.2) S hs x hx I B (fun i => (b i).1)
      (boundarySymbols nz a inj box edge B r) y
    intro i
    dsimp only
    rw [← (b i).2]
    exact v i
end I4Base
