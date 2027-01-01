import ArticleOne.I4ContactoDescentRemainderMatrix

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

private abbrev DifferenceColumns (k r m : ℕ) := Blocks k r → Fin (m+1)

theorem differenceMinorRowAdvantage (r d W : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      let k := r+1
      let B := Fintype.card (Blocks k r)*m*W
      Fintype.card (PrivateRemainderRows (k+1) r d B) < Fintype.card (DifferenceColumns k r m) := by
  let k := r+1
  let R := k*(r+1)
  let C := ((r+1)*d)^(k+1) * (R*W+1)^((k+1)*r)
  let m := C+1
  refine ⟨m,by unfold m; omega,?_⟩
  let B := R*m*W
  have cap : B+1 ≤ (R*W+1)*(m+1) := by unfold B; nlinarith
  have ex : R = (k+1)*r+1 := by unfold R k; ring
  change Fintype.card (PrivateRemainderRows (k+1) r d (Fintype.card (Blocks k r)*m*W)) <
    Fintype.card (DifferenceColumns k r m)
  simp only [PrivateRemainderRows,DifferenceColumns,BlockCode,Blocks,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,← mul_assoc (r+1) d,mul_pow,← pow_mul,mul_comm r (k+1)]
  rw [← mul_pow (r+1) d]
  change ((r+1)*d)^(k+1)*(B+1)^((k+1)*r) < (m+1)^R
  calc
    _ ≤ ((r+1)*d)^(k+1)*((R*W+1)*(m+1))^((k+1)*r) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = C*(m+1)^((k+1)*r) := by simp only [C,mul_pow]; ring
    _ < (m+1)*(m+1)^((k+1)*r) :=
      Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by positivity)
    _ = (m+1)^R := by rw [ex,pow_succ,mul_comm]

private def differenceExponent {k r m : ℕ} (u : DifferenceColumns k r m) : Blocks k r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (u j).val)

private theorem differenceExponent_injective (k r m : ℕ) :
    Function.Injective (differenceExponent (k:=k) (r:=r) (m:=m)) := by
  intro u v e
  funext j
  apply Fin.ext
  exact congrArg (fun w : Blocks k r →₀ ℕ => w j) e

private theorem differenceColumnRelation {R : Type} [CommRing R] {k r m : ℕ}
    (c : DifferenceColumns k r m → R)
    (zero : ∑ i, C (c i)*powers (differences fun u : Blocks (k+1) r =>
      (X u : MvPolynomial (Blocks (k+1) r) R)) (fun j => (i j).val) = 0) :
    ∀ i, c i = 0 := by
  let φ := descentDifferenceEmbedding R k r
  let P : MvPolynomial (Blocks k r) R := ∑ i, monomial (differenceExponent i) (c i)
  have pe : φ P = 0 := by
    rw [← zero,show φ P = ∑ i, φ (monomial (differenceExponent i) (c i)) by rw [show P = _ from rfl,map_sum]]
    apply sum_congr rfl
    intro i _
    rw [show φ (monomial (differenceExponent i) (c i)) =
      aeval (differences fun u : Blocks (k+1) r => (X u : MvPolynomial (Blocks (k+1) r) R))
        (monomial (differenceExponent i) (c i)) from rfl,aeval_monomial,
      Finsupp.prod_fintype _ _ (by simp)]
    rfl
  have pz : P = 0 := (map_eq_zero_iff _ (descentDifferenceEmbedding_injective R k r)).mp pe
  intro i
  have coeff := congrArg (fun q : MvPolynomial (Blocks k r) R => q.coeff (differenceExponent i)) pz
  change _ = (0:R) at coeff
  rw [show P = _ from rfl,coeff_sum,sum_eq_single_of_mem i (mem_univ i)] at coeff
  · simpa [coeff_monomial] using coeff
  · intro j _ ne
    rw [coeff_monomial,ite_eq_right (fun e => ne (differenceExponent_injective k r m e))]

/-- The coefficients in \(z\) and the fixed variables form their own polynomial ring. -/
abbrev DescentPolynomialRing (Y : Type) (k r : ℕ) := MvPolynomial (Blocks (k+1) r) (Form Y)

def descentZ (Y : Type) (k r : ℕ) : DescentPolynomialRing Y k r := C (X none)
def descentFixed {Y : Type} (k r : ℕ) (j : Y) : DescentPolynomialRing Y k r := C (X (some j))

private theorem fixedCoefficientInterpretation {Y : Type} (k r : ℕ) (F : Form Y) :
    aeval (assign (descentZ Y k r) (descentFixed k r)) F = C F := by
  have e : aeval (assign (descentZ Y k r) (descentFixed k r)) =
      IsScalarTower.toAlgHom K (Form Y) (DescentPolynomialRing Y k r) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp [assign,descentZ,descentFixed,algebraMap_eq]
  exact DFunLike.congr_fun e F

private def differenceInput {Y : Type} {k r m : ℕ} (u : DifferenceColumns k r m) :
    DescentPolynomialRing Y k r :=
  powers (differences (fun i => (X i : DescentPolynomialRing Y k r))) (fun j => (u j).val)

set_option maxHeartbeats 1500000 in
/-- Minor descent on differences in an ambient algebra, before evaluation of series. -/
theorem signedDifferenceDescentInAlgebra (Y : Type) [Fintype Y] (r d : ℕ) :
    let k := r+1
    ∃ m : ℕ, 0 < m ∧ ∀ (A : Type) [CommRing A] [Algebra K A]
      (z : A) (y : Y → A) (x : Blocks (k+1) r → A) (h : ℕ) (Q : Ideal A),
      privateSystem Q z y x h d →
      (∀ c : DifferenceColumns k r m → Form Y,
        (∑ i, aeval (assign z y) (c i)*powers (differences x) (fun j => (i j).val)) = 0 →
          ∀ i, c i = 0) →
      ∃ (F : Form Y) (P : MvPolynomial (Blocks k r) (Form Y)),
        F ≠ 0 ∧ P ≠ 0 ∧
        aeval (assign z y) F * eval₂Hom (aeval (assign z y)).toRingHom (differences x) P ∈ Q := by
  let k := r+1
  obtain ⟨W,w,positive,upper,unique⟩ := privateWeights (Blocks (k+1) r) d
  obtain ⟨m,pm,more⟩ := differenceMinorRowAdvantage r d W
  refine ⟨m,pm,?_⟩
  intro A _ _ z y x h Q eq ind
  let π := Ideal.Quotient.mkₐ K Q
  obtain ⟨leading,F,nz,cap,pivots⟩ := privateDivisionExactLeading (π z) (π ∘ y) (π ∘ x)
    w positive unique eq
  let B := Fintype.card (Blocks k r)*m*W
  let denom : Form Y := (∏ i, F i)^B
  have denomNZ : denom ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => (nz i).1)
  let a := aeval (assign z y) denom
  let input (i : DifferenceColumns k r m) := powers (differences x) (fun j => (i j).val)
  have clear : π a = (∏ i, aeval (assign (π z) (π ∘ y)) (F i))^B := by
    exact (assignMap π z y denom).trans (by simp only [denom,map_pow,map_prod])
  have support (i : DifferenceColumns k r m) :
      π (a*input i) ∈ strip (π z) (π ∘ y) (π ∘ x)
        (B*((k+1)*h)) (B*((k+1)*d)) (fun v => mass w v ≤ B ∧ reducedBlock d v) := by
    have low := privateProduct (z:=π z) (y:=π ∘ y) (x:=π ∘ x) upper
      (fun j => (i j).val) (fun j => Nat.le_of_lt_succ (i j).isLt)
    have init := lowStart (p:=avoidsLeading leading) (N:=0) (j:=0) le_rfl low
    simp only [pow_zero,one_mul] at init
    have red := privateDivision pivots B B init
    rw [zero_add,zero_add] at red
    rw [map_mul,clear]
    have compat : π (input i) = powers (differences (π ∘ x)) (fun j => (i j).val) := by
      simp [input,powers,differences]
    rw [compat]
    apply (Submodule.span_mono ?_) red
    rintro g ⟨j,hj,b,hb,v,⟨hv,standard⟩,rfl⟩
    exact ⟨j,hj,b,hb,v,⟨hv,avoidsLeading_reducedBlock cap standard⟩,rfl⟩
  obtain ⟨M,_,t,rows,cols,_,pNZ,ideal⟩ :=
    signedEliminationOfStrips Q z y x positive a input ind more support
  let P : MvPolynomial (Blocks k r) (Form Y) :=
    ∑ l : Fin (t+1), monomial (differenceExponent (cols l)) (descentCofactor M rows cols l)
  have pEq : eval₂Hom (aeval (assign z y)).toRingHom (differences x) P =
      ∑ l : Fin (t+1), aeval (assign z y) (descentCofactor M rows cols l)*input (cols l) := by
    rw [show P = _ from rfl,map_sum]
    apply sum_congr rfl
    intro i _
    rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
    rfl
  exact ⟨denom,P,denomNZ,fun h => pNZ (by rw [← pEq,h,map_zero]),by rwa [pEq]⟩

/-- The independence test of the difference descent holds in the free polynomial ring. -/
theorem differenceColumnTest (Y : Type) {k r m : ℕ}
    (c : DifferenceColumns k r m → Form Y)
    (e : (∑ i, aeval (assign (descentZ Y k r) (descentFixed k r)) (c i) *
      powers (differences fun u : Blocks (k+1) r => (X u : DescentPolynomialRing Y k r))
        (fun j => (i j).val)) = 0) : ∀ i, c i = 0 :=
  differenceColumnRelation c (by simpa only [fixedCoefficientInterpretation] using e)

end
end I4Contacto
