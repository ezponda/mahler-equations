import Exact.FixedOutside

/-! Polynomial sections via congruences in the prime variable. All
denominator multipliers can be chosen before the level of rotation. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S : Alphabet} {L : Labels} {p : ℕ}

theorem rationalInFamily {f : Series} (hf : SolutionOn S f) (hr : f ∈ rational) :
    f ∈ seedSpace := by
  obtain ⟨hs,z,P,hp,a⟩ := hf
  exact rationalSeedSpace (maximalPole hs hp z hr a)

theorem meanFamily (hp : p.Prime) {f : Series} (hf : SolutionOn S f) (n : ℕ) :
    V (p^n) (down (p^n) f) ∈ family hf.1 := by
  obtain ⟨g,e⟩ := meanFormula hp n f
  have v := (family hf.1).sum_mem (t:=Finset.range (p^n))
    (fun j _ => (familyIff hf.1 _).mpr (rotatedSolution hp hf (g^j)))
  rw [e] at v
  have nz : ((p^n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
  simpa only [inv_smul_smul₀ nz] using (family hf.1).smul_mem (((p^n : ℕ) : K)⁻¹) v

theorem fixedCongruences (hs : PrimeSet S) (t : S) {P : MvPolynomial S K}
    (nz : P ≠ 0) {A : L → MvPolynomial S K} {f : Series}
    (hz : PowerSeries.constantCoeff f = 0) (eq : applyOp S P f = expression S L A)
    (fix : f ∈ fixedMod t.val) (i : L) (n : ℕ) :
    ∃ C, P ∣ A i-X t^n*C := by
  have hp := hs _ t.property
  have hr := eq.symm ▸ expressionAllowed hs A
  have hf : SolutionOn S f := ⟨hs,hz,P,nz,hr⟩
  let d := t.val^n
  let u := V d (down d f)
  have h : f-u ∈ family hs := (family hs).sub_mem ((familyIff hs _).mpr hf) (meanFamily hp hf n)
  have r : f-u ∈ rational := fixedResidual hp fix n
  have m := rationalInFamily ((familyIff hs _).mp h) r
  have a : applyOp S P (f-u) ∈ seedSpace := rationalSeedSpace (allowedOp hs P (seedSpaceAllowed m))
  obtain ⟨l,e⟩ := opLinear hs P
  have diff : applyOp S P (f-u) = applyOp S P f - V d (applyOp S P (down d f)) := by
    rw [← e,map_sub,e,e,opCommutes hs P (show 0 < d from pow_pos hp.pos _)]
  rw [diff] at a
  have b := seedSpace.sub_mem (rationalSeedSpace hr) a
  rw [sub_sub_cancel] at b
  have c := downPower hp b n
  rw [cancelDown (pow_pos hp.pos _)] at c
  rw [eq] at diff
  exact residualCongruence hs t n nz h.1 r c diff i

theorem commonSectionMultiplier {P : MvPolynomial S K} {A : L → MvPolynomial S K}
    (x : MvPolynomial S K) (h : ∀ i, ∀ n : ℕ, ∃ C, P ∣ A i-x^n*C) :
    ∃ B, (x ∣ 1-B) ∧ ∀ i, P ∣ B*A i := by
  classical
  choose B b using fun i => congruenceMultiplier P (A i) x (h i)
  refine ⟨∏ i, B i,?_,fun i => (b i).2.trans
    (mul_dvd_mul_right (Finset.dvd_prod_of_mem B (Finset.mem_univ i)) _)⟩
  suffices ∀ s : Finset L, x ∣ 1-∏ i ∈ s, B i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ne ih =>
    rw [Finset.prod_insert ne,show 1-B a*(∏ i ∈ s, B i) =
      (1-B a)+B a*(1-∏ i ∈ s, B i) by ring]
    exact dvd_add (b a).1 (dvd_mul_of_dvd_right ih _)

theorem fixedDenominator (hs : PrimeSet S) (t : S) {P : MvPolynomial S K}
    (nz : P ≠ 0) {A : L → MvPolynomial S K} {f : Series}
    (hz : PowerSeries.constantCoeff f = 0) (eq : applyOp S P f = expression S L A)
    (fix : f ∈ fixedMod t.val) :
    ∃ D : MvPolynomial S K, applyOp S (1-X t*D) f ∈ seedSpace := by
  obtain ⟨B,⟨D,d⟩,div⟩ := commonSectionMultiplier (X t) (fixedCongruences hs t nz hz eq fix)
  choose C c using div
  refine ⟨D,?_⟩
  have z := (expressionAllowed hs C).1
  have identity : applyOp S B f = expression S L C := by
    apply uniqueness hs nz ((opNormalized _ hz).trans z.symm)
    rw [← opMul hs _ _ hz,mul_comm,opMul hs _ _ hz,eq,expressionAction hs,expressionAction hs]
    exact congrArg (expression S L) (funext c)
  rw [← d,sub_sub_cancel,identity]
  exact rationalSeedSpace (expressionAllowed hs C)
end ArticleI
