import ArticleOne.I4ContactoGrlexDifferenceMinor

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

variable {Y : Type} [Fintype Y] {p r : ℕ} {S : Alphabet} {y : Y → Series}
variable {f : Fin (r+1) → Series}

set_option maxHeartbeats 1500000 in
/-- Evaluate the polynomial identity after the minors are taken. -/
theorem grlexContactFromCertificate {k : ℕ} {W : Type}
    (g : Fin (k+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (v : W → Series) (hv : contactList v)
    (embed : Form W →ₐ[K] MinorRing Y (Blocks (k+1) r))
    (evalEmbed : ∀ P, aeval (assign PowerSeries.X (Sum.elim y (privateRows g f))) (embed P) =
      aeval (assign PowerSeries.X v) P)
    (elim : ∀ d, ∃ C : ℕ, ∀ h : ℕ, ∀ E : Fin (k+1) → PrivatePolynomial Y (Blocks (k+1) r),
      (∀ j, BlockEquation j h d (E j)) → GrlexMinorCertificate embed E h C) :
    contactList (Sum.elim y f) := by
  let J := Blocks (k+1) r
  let x := privateRows g f
  let φ : MinorRing Y J →ₐ[K] Series := aeval (assign PowerSeries.X (Sum.elim y x))
  intro d
  obtain ⟨m,U,_,rotateEq⟩ := exactRotatedBlockEquations g fix hy f d
  obtain ⟨C,eliminate⟩ := elim d
  obtain ⟨L,slow⟩ := hy d
  obtain ⟨A,multiplier⟩ := hy C
  obtain ⟨B,privateEstimate⟩ := hv C
  let M := (A+B)*(C*(m+1)+1)
  refine ⟨max L M,?_⟩
  intro h P ne deg
  by_cases flat : ∀ u ∈ P.support, ∀ i, u (some (.inr i)) = 0
  · obtain ⟨i,hi,ci⟩ := fixedFibreContact f slow P ne deg flat
    exact ⟨i,hi.trans (Nat.mul_le_mul_right _ (le_max_left L M)),ci⟩
  push Not at flat
  obtain ⟨E,sys,bounds,ev⟩ := rotateEq h P deg flat
  let h₀ := blockFamilyZDegree E
  have h₀le : h₀ ≤ h+m :=
    blockFamilyZDegree_le E (fun j u hu v hv => (bounds j u hu v hv).1)
  obtain ⟨D,P',dNZ,pNZ,dDegree,pDegree,Q,identity⟩ :=
    eliminate h₀ E (blockEquationAtFamilyZDegree E sys)
  let D₀ := aeval (assign (minorZ Y J) minorSlow) D
  let P₀ := embed P'
  let equation := flattenGrlex ∘ E
  have ideal : D₀*P₀ ∈ Ideal.span (Set.range equation) := by
    change aeval (assign (minorZ Y J) minorSlow) D * embed P' ∈ _
    rw [identity]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))
  by_contra! contra
  let n := max L M*(h+1)+1
  have high (i : ℕ) (hi : i < n) :
      PowerSeries.coeff i (aeval (assign PowerSeries.X (Sum.elim y f)) P) = 0 :=
    contra i (Nat.le_of_lt_succ hi)
  have small (j : Fin (k+1)) : φ (equation j) ∈ precision n := by
    change aeval (assign PowerSeries.X (Sum.elim y x)) (flattenGrlex (E j)) ∈ precision n
    rw [flattenGrlexEval,ev]
    exact rotationPreservesPrecision _ _ _ n high
  obtain ⟨i,hi,ci⟩ := multiplier (C*h₀) D dNZ dDegree
  obtain ⟨j,hj,cj⟩ := privateEstimate (C*h₀) P' pNZ pDegree
  have ci' : PowerSeries.coeff i (φ D₀) ≠ 0 := by
    change PowerSeries.coeff i (aeval (assign PowerSeries.X (Sum.elim y x))
      (aeval (assign (minorZ Y J) minorSlow) D)) ≠ 0
    rwa [minorSlowEval]
  have cj' : PowerSeries.coeff j (φ P₀) ≠ 0 := by
    change PowerSeries.coeff j (aeval (assign PowerSeries.X (Sum.elim y x)) (embed P')) ≠ 0
    rwa [evalEmbed]
  have impossible : n ≤ max L M*(h+1) := calc
    n ≤ i+j := precisionOfDescentIdeal φ equation small ideal ci' cj'
    _ ≤ (A+B)*(C*h₀+1) := by rw [add_mul]; exact Nat.add_le_add hi hj
    _ ≤ (A+B)*(C*(h+m)+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left C h₀le) _)
    _ ≤ M*(h+1) := minorHeightBudget A B C m h
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right L M)
  exact (Nat.not_succ_le_self _) impossible

/-- First contact step with the grlex column certificates. -/
theorem firstGrlexMinorContact (hp : p.Prime) (hs : PrimeSet S)
    (ord : OrderOfContact (S.erase p)) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (hf : ∀ i, SolutionOn (S.erase p) (f i)) (li : LinearIndependent K (mobile p ∘ f)) :
    contactList (Sum.elim y f) := by
  let k := Fintype.card Y
  obtain ⟨g,_,lin⟩ := privateIndependent hp (smallerAlphabet hs p) hf li k
  let x := privateRows g f
  have hx : contactList x := smallerContact ord (fun i => rotatedSolution hp (hf i.2) (g i.1)) lin
  exact grlexContactFromCertificate g fix hy x hx
    (aeval (assign (minorZ Y (Blocks (k+1) r)) minorPrivate))
    (minorPrivateEval PowerSeries.X y x) (grlexFirstMinors Y r)

private theorem grlexContactOfRenamed {I J : Type} (f : J → Series) (e : I → J)
    (inj : Function.Injective e) (hf : contactList f) : contactList (f ∘ e) := by
  intro d
  obtain ⟨C,contact⟩ := hf d
  refine ⟨C,?_⟩
  intro h P ne deg
  let g : Option I → Option J := Option.map e
  have nz : rename g P ≠ 0 := (map_ne_zero_iff _ (rename_injective g (Option.map_injective inj))).mpr ne
  obtain ⟨i,hi,ci⟩ := contact h (rename g P) nz (formRenameDegrees e inj deg)
  have compatible : assign PowerSeries.X f ∘ g = assign PowerSeries.X (f ∘ e) := by
    funext j
    cases j <;> rfl
  rw [aeval_rename,compatible] at ci
  exact ⟨i,hi,ci⟩

/-- General contact step: the differences consume the first grlex case. -/
theorem secondGrlexMinorContact (hp : p.Prime) (hs : PrimeSet S)
    (ord : OrderOfContact (S.erase p)) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (hf : ∀ i, SolutionOn S (f i)) (li : LinearIndependent K (mobile p ∘ f)) :
    contactList (Sum.elim y f) := by
  let k := r+1
  let J := Blocks (k+1) r
  let I := Blocks k r
  obtain ⟨g,g0,_,_,diffOn,diffLI⟩ := privateDescent hp hs hf li k
  let x : J → Series := privateRows g f
  have diff : differences x = privateDifferences g f := by
    funext j
    simp [differences,x,privateRows,g0,rotateOne,privateDifferences,increment]
  have hx : contactList (Sum.elim y (differences x)) := by
    rw [diff]
    let m := (r+1)*(r+1)-1
    have card : Fintype.card I = m+1 := by
      have positive : 0 < (r+1)*(r+1) := by positivity
      change Fintype.card (Fin k × Fin (r+1)) = m+1
      simp only [Fintype.card_prod,Fintype.card_fin]
      unfold k m
      omega
    let e : I ≃ Fin (m+1) := Fintype.equivFinOfCardEq card
    let f' := privateDifferences g f ∘ e.symm
    have test : contactList (Sum.elim y f') :=
      firstGrlexMinorContact hp hs ord fix hy (fun i => diffOn (e.symm i)) (diffLI.comp e.symm e.symm.injective)
    have restore : Sum.elim y f' ∘ Equiv.sumCongr (Equiv.refl Y) e =
        Sum.elim y (privateDifferences g f) := by
      funext i
      cases i <;> simp [f']
    rw [← restore]
    exact grlexContactOfRenamed _ _ (Equiv.sumCongr (Equiv.refl Y) e).injective test
  exact grlexContactFromCertificate g fix hy (Sum.elim y (differences x)) hx
    (aeval (assign (minorZ Y J) (Sum.elim minorSlow (differences minorPrivate))))
    (grlexDifferenceEval PowerSeries.X y x) (grlexDifferenceMinors Y r)

end
end I4Contacto
