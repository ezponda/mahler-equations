import Exact.Rotation
import Exact.Copies

/-! Section 7.4 for actual functions, with no spectral or recurrence
assumption on the orbit span. The number k denotes the extra copies. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S : Alphabet} {p : ℕ}

theorem scalarOrbitFixed (hp : p.Prime) (hs : PrimeSet S) {P : MvPolynomial S K}
    (unit : constantCoeff P ≠ 0) {f : Series} (hr : applyOp S P f ∈ rational)
    (U : Submodule K (Moving p)) [FiniteDimensional K U]
    (stay : ∀ g, rotations p g (mobile p f) ∈ U) : mobile p f = 0 := by
  let c := P.coeff 0
  have nc : c ≠ 0 := by rw [constantCoeff_eq] at unit;exact unit
  let T (a : S →₀ ℕ) := (-c⁻¹ * P.coeff a) • dilateMoving p (index S a) (indexPos hs a)
  have large (a) (ha : a ∈ P.support.erase 0) : 1 < index S a := by
    have ne := (Finset.mem_erase.mp ha).1
    have pos := indexPos hs a
    by_contra! h
    exact ne (indexInj hs (by rw [show index S a = 1 by omega];simp [index]))
  apply mobileFixedZero hp
  apply finiteOrbitFixed (rotations p) (rootsPeriodic hp) (rootsDivisible hp) U stay
    (P.support.erase 0) (index S) large T
  intro g
  have z : mobile p (applyOp S P f) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (rationalFixed p hr)
  have e := congrArg (rotations p g) z
  rw [applyOp,← Finset.sum_erase_add _ _ (mem_support_iff.mpr nc),
    show index S 0 = 1 by simp [index],Vone] at e
  simp only [map_add,map_sum,map_smul,map_zero] at e
  have a := congrArg (fun x => (-c⁻¹) • x) (eq_neg_of_add_eq_zero_left e)
  rw [neg_smul_neg,show P.coeff 0 = c from rfl,inv_smul_smul₀ nc,
    Finset.smul_sum] at a
  refine a.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [rotateMoving g (indexPos hs i),smul_smul]
  rfl

variable {ι : Type} [Fintype ι] {f : ι → Series}

theorem scalarEscape (hp : p.Prime) (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) :
    EscapesOn (rotations p) (Submodule.span K (Set.range (mobile p ∘ f))) := by
  obtain ⟨P,hp0,r⟩ := commonOperator hs hf
  intro U _ v hv stay
  rw [← Fintype.range_linearCombination] at hv
  obtain ⟨c,rfl⟩ := hv
  have e : Fintype.linearCombination K (mobile p ∘ f) c = mobile p (∑ i, c i • f i) := by
    simp [Fintype.linearCombination_apply]
  rw [e] at stay ⊢
  apply scalarOrbitFixed hp hs hp0 _ U stay
  obtain ⟨l,a⟩ := opLinear hs P
  rw [← a,map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨_,N,D,t,_⟩ := r i
  rw [map_smul,a]
  exact rational.smul_mem _ (show applyOp S P (f i) ∈ rational from ⟨N,D,t⟩)

theorem independentRotations (hp : p.Prime) (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) (k : ℕ) :
    ∃ gs : Fin (k+1) → Rot p, (∃ i, gs i = 1) ∧
      ∀ a : Fin (k+1) → ι → K,
        (∑ j, rotate (gs j) (∑ i, a j i • f i)) ∈ fixedMod p →
        ∀ j, (∑ i, a j i • f i) ∈ fixedMod p := by
  let U := Submodule.span K (Set.range (mobile p ∘ f))
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨gs,id,ind⟩ := independentCopies (rotations p) (rootsPeriodic hp) U (scalarEscape hp hs hf) k
  refine ⟨gs,id,?_⟩
  intro a h
  let z := fun j => ∑ i, a j i • f i
  have mem (j) : mobile p (z j) ∈ U := by
    rw [show z j = ∑ i, a j i • f i from rfl,map_sum]
    exact U.sum_mem (fun i _ => by
      rw [map_smul]
      exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f:=mobile p ∘ f) i)))
  let v : Fin (k+1) → U := fun j => ⟨_,mem j⟩
  have sum : ∑ j, rotations p (gs j) (v j).val = 0 := by
    change ∑ j, rotations p (gs j) (mobile p (z j)) = 0
    simp only [rotationValue,← map_sum]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  intro j
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (ind v sum j))
end ArticleI
