import Exact.Sections

/-! Characterization of rotation invariants for the order estimate.
The geometric polynomial gives a uniform expression for the rational
increments, valid simultaneously at every root in the specified level. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S : Alphabet} {L : Labels} {f : Series}

def sectionSum (t : S) (D : MvPolynomial S K) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (X t*D)^j

theorem sectionIdentity (hs : PrimeSet S) (t : S) (D : MvPolynomial S K)
    (hz : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    applyOp S (sectionSum t D n) (applyOp S (1-X t*D) f) =
      f - V (t.val^n) (applyOp S (D^n) f) := by
  have eq : sectionSum t D n * (1-X t*D) = 1-(X t*D)^n := by
    unfold sectionSum
    linear_combination -geom_sum_mul (X t*D) n
  rw [← opMul hs _ _ hz,eq,opSub,opOne,mul_pow,opMul hs _ _ hz,
    opPrimePower hs t n (opNormalized _ hz)]

theorem incrementFormula (hs : PrimeSet S) (t : S) (D : MvPolynomial S K)
    (hz : PowerSeries.constantCoeff f = 0) (n : ℕ) (g : Rot t.val)
    (e : g^(t.val^n) = 1) :
    increment f g =
    increment (applyOp S (sectionSum t D n) (applyOp S (1-X t*D) f)) g := by
  rw [sectionIdentity hs t D hz n,increment,increment,map_sub,
    rotateDilate g (pow_pos (hs _ t.property).pos _),e,rotateOne,sub_sub_sub_cancel_right]

theorem fixedOfDenominator (hs : PrimeSet S) (t : S) (D : MvPolynomial S K)
    (hz : PowerSeries.constantCoeff f = 0) (hr : applyOp S (1-X t*D) f ∈ seedSpace) :
    f ∈ fixedMod t.val := by
  intro g
  obtain ⟨n,e⟩ := g.property
  change increment f g ∈ rational
  rw [incrementFormula hs t D hz n g (Subtype.ext e)]
  obtain ⟨_,N,B,r,_⟩ := allowedOp hs (sectionSum t D n) (seedSpaceAllowed hr)
  have h : applyOp S (sectionSum t D n) (applyOp S (1-X t*D) f) ∈ rational := ⟨N,B,r⟩
  exact rational.sub_mem (rotateRational g h) h

theorem invariantCriterion (hs : PrimeSet S) (t : S) {P : MvPolynomial S K}
    (nz : P ≠ 0) {A : L → MvPolynomial S K}
    (hz : PowerSeries.constantCoeff f = 0) (eq : applyOp S P f = expression S L A) :
    f ∈ fixedMod t.val ↔ ∃ D : MvPolynomial S K, applyOp S (1-X t*D) f ∈ seedSpace := by
  refine ⟨fixedDenominator hs t nz hz eq,?_⟩
  rintro ⟨D,d⟩
  exact fixedOfDenominator hs t D hz d

theorem sectionCriterion (hs : PrimeSet S) (t : S) {P : MvPolynomial S K}
    (nz : P ≠ 0) {A : L → MvPolynomial S K}
    (hz : PowerSeries.constantCoeff f = 0) (eq : applyOp S P f = expression S L A) :
    f ∈ fixedMod t.val ↔ ∀ i, ∀ n : ℕ, ∃ C, P ∣ A i-X t^n*C := by
  refine ⟨fixedCongruences hs t nz hz eq,?_⟩
  intro h
  obtain ⟨B,⟨D,d⟩,div⟩ := commonSectionMultiplier (X t) h
  apply fixedOfDenominator hs t D hz
  rw [← d,sub_sub_cancel]
  have e : applyOp S P (applyOp S B f) = expression S L (fun i => B*A i) := by
    rw [← opMul hs _ _ hz,mul_comm,opMul hs _ _ hz,eq,expressionAction hs]
  exact rationalInFamily (S:=S) ⟨hs,opNormalized _ hz,P,nz,e.symm ▸ expressionAllowed hs _⟩
    ((scalarRational hs nz (opNormalized _ hz) e).mpr div)
end ArticleI
