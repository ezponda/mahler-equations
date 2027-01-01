import Exact.Intersection

/-! The fixed subspace intersects the family with the prime removed
only in rational series, without restricting the seed conductors. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {S T : Alphabet} {L : Labels} {p : ℕ}

theorem opPrimePower (ht : PrimeSet T) (t : T) (n : ℕ)
    {f : Series} (hz : PowerSeries.constantCoeff f = 0) :
    applyOp T (X t ^ n) f = V (t.val^n) f := by
  induction n with
  | zero => rw [pow_zero,pow_zero,opOne,Vone]
  | succ n ih =>
    rw [pow_succ',opMul ht _ _ hz,opVar,ih,Vcompose (ht _ t.property).ne_zero
      (pow_ne_zero _ (ht _ t.property).ne_zero),pow_succ']

theorem residualCongruence (ht : PrimeSet T) (t : T) (n : ℕ)
    {P : MvPolynomial T K} (nz : P ≠ 0) {A : L → MvPolynomial T K}
    {f R : Series} (hz : PowerSeries.constantCoeff f = 0) (hr : f ∈ rational)
    (r : R ∈ seedSpace) (eq : applyOp T P f = expression T L A - V (t.val^n) R) (i : L) :
    ∃ C, P ∣ A i-X t^n*C := by
  obtain ⟨D,B,hd,build⟩ := finiteExpression r
  let U := T ∪ D
  let J := L ∪ B
  have hu : PrimeSet U := primeUnion ht hd
  have h : T ⊆ U := Finset.subset_union_left
  have g : L ⊆ J := Finset.subset_union_left
  obtain ⟨C,c⟩ := build U J hu Finset.subset_union_right Finset.subset_union_right
  have step : applyOp U (widen h P) f = expression U J
      (fun j => raiseVector h J A j - widen h (X t^n) * C j) := by
    rw [widenAction ht hu h P hz,eq,raiseExpression ht hu h g A,
      ← opPrimePower ht t n (seedSpaceAllowed r).1,
      ← widenAction ht hu h _ (seedSpaceAllowed r).1,c,expressionAction hu]
    simp only [expression,opSub,Finset.sum_sub_distrib]
  have dvd := (scalarRational hu (widenNe h nz) hz step).mp hr (raiseLabel g i)
  rw [raiseEntry] at dvd
  have z := map_dvd (restrictOp T U) dvd
  rw [map_sub,map_mul,retractOp,retractOp,retractOp] at z
  exact ⟨_,z⟩

theorem fixedOutside (hp : p.Prime) (absent : p ∉ S) {f : Series}
    (hf : SolutionOn S f) : f ∈ fixedMod p ↔ f ∈ rational := by
  refine ⟨fun fix => ?_,fun h => rationalFixed p h⟩
  obtain ⟨hs,z,P,nz,r⟩ := hf
  obtain ⟨D,L,hd,build⟩ := finiteExpression (rationalSeedSpace r)
  let T := S ∪ (D ∪ {p})
  have ht : PrimeSet T := primeUnion hs (primeUnion hd (by simpa [PrimeSet]))
  have h : S ⊆ T := Finset.subset_union_left
  let t : T := ⟨p,by simp [T]⟩
  obtain ⟨A,e⟩ := build T L ht
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) (by rfl)
  apply (scalarRational ht (widenNe h nz) z ((widenAction hs ht h P z).trans e)).mpr
  intro i
  apply outsideIntersection h t absent nz
  intro n
  let u := V (p^n) (down (p^n) f)
  have zu : PowerSeries.constantCoeff u = 0 := by
    simp [u,V,downCoeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,z]
  have zr : PowerSeries.constantCoeff (f-u) = 0 := by rw [map_sub,z,zu,sub_zero]
  apply residualCongruence ht t n (widenNe h nz) zr (fixedResidual hp fix n)
    (downPower hp (rationalSeedSpace r) n) _ i
  obtain ⟨l,a⟩ := opLinear hs P
  rw [widenAction hs ht h P zr,← a,map_sub,a,a,downOperator hs hp absent,e]
  exact congrArg (fun y => expression T L A - y) (opCommutes hs P (pow_pos hp.pos n) _)
end ArticleI
