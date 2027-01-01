import Core.Return154
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
noncomputable section
namespace II155
open Polynomial
variable {F A E : Type} [Field F] [Field A] [Field E] [IsAlgClosed A]

theorem rangeRoot (i : A →+* E) (x : E) (p : E[X]) (pn : p ≠ 0)
    (root : p.eval x = 0) (coeffs : ∀ n : ℕ, p.coeff n ∈ Set.range i) :
    x ∈ Set.range i := by
  obtain ⟨Q,hQ⟩ := (mem_lifts (f := i) p).mp ((lifts_iff_coeff_lifts (f := i) p).mpr coeffs)
  have nq : Q ≠ 0 := by
    intro e
    rw [e,Polynomial.map_zero] at hQ
    exact pn hQ.symm
  exact (IsAlgClosed.splits Q).mem_range_of_isRoot nq
    (i := i) (x := x) (by rw [hQ]; exact root)

theorem rangePower (i : A →+* E) (x : E) {q : ℕ} (hq : 0 < q)
    (h : x^q ∈ Set.range i) : x ∈ Set.range i := by
  obtain ⟨a,e⟩ := h
  have nn : (X^q - C a : A[X]) ≠ 0 := by
    intro z
    have H := congrArg natDegree (sub_eq_zero.mp z)
    simp only [natDegree_X_pow,natDegree_C] at H
    omega
  exact (IsAlgClosed.splits _).mem_range_of_isRoot nn
    (i := i) (x := x) (by simp [IsRoot,e])

theorem rangeAlg [Algebra F A] [Algebra.IsAlgebraic F A]
    (i k : A →+* E)
    (h : ∀ a : F, k (algebraMap F A a) ∈ Set.range i) :
    ∀ z, k z ∈ Set.range i := by
  intro z
  obtain ⟨P,hn,hz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  let Q := P.map (algebraMap F A)
  have qn : Q ≠ 0 := Polynomial.map_ne_zero hn
  have qz : Q.eval z = 0 := by unfold Q; rw [eval_map]; exact hz
  apply rangeRoot i (k z) (Q.map k) (Polynomial.map_ne_zero qn)
  · rw [eval_map_apply,qz,map_zero]
  · intro n
    unfold Q
    rw [coeff_map,coeff_map]
    exact h _
omit [IsAlgClosed A] in
theorem rangeRat {C : Type} [Field C] (i : A →+* E) (k : RatFunc C →+* E)
    (fix : ∀ a : C, k (RatFunc.C a) ∈ Set.range i) (move : k RatFunc.X ∈ Set.range i) :
    ∀ z, k z ∈ Set.range i := by
  have pol (p : C[X]) : k (algebraMap C[X] (RatFunc C) p) ∈ Set.range i := by
    induction p using Polynomial.induction_on with
    | C a => rw [RatFunc.algebraMap_C]; exact fix a
    | add f g hf hg =>
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := hg
      exact ⟨x+y,by rw [map_add,hx,hy,map_add,map_add]⟩
    | monomial n a hf =>
      rw [pow_succ,← mul_assoc]
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := move
      exact ⟨x*y,by simp only [map_mul,hx,hy,map_mul,map_mul,RatFunc.algebraMap_X]⟩
  intro z
  induction z using RatFunc.induction_on with
  | _ p q hq =>
    obtain ⟨x,hx⟩ := pol p
    obtain ⟨y,hy⟩ := pol q
    exact ⟨x/y,by rw [map_div₀,hx,hy,map_div₀]⟩

omit [IsAlgClosed A] in
theorem transport (i k : A →+* E)
    (h : ∀ z, k z ∈ Set.range i) (g : ∀ z, i z ∈ Set.range k) :
    ∃ σ : A ≃+* A, ∀ z, i (σ z) = k z := by
  choose f e using h
  let s : A →+* A :=
    { toFun := f
      map_one' := i.injective (by rw [e,map_one,map_one])
      map_zero' := i.injective (by rw [e,map_zero,map_zero])
      map_add' := fun a b => i.injective (by rw [e,map_add,map_add,e,e])
      map_mul' := fun a b => i.injective (by rw [e,map_mul,map_mul,e,e]) }
  have sur : Function.Surjective s := by
    intro x
    obtain ⟨z,hz⟩ := g x
    exact ⟨z,i.injective ((e z).trans hz)⟩
  exact ⟨RingEquiv.ofBijective s ⟨s.injective,sur⟩,e⟩
theorem restrict (C E : Type) [Field C] [Field E] (q : ℕ) (hq : 2 ≤ q)
    (inc : AlgebraicClosure (RatFunc C) →+* E) (τ : E →+* E)
    (fix : ∀ a : C, τ (inc (algebraMap (RatFunc C) _ (RatFunc.C a))) =
      inc (algebraMap (RatFunc C) _ (RatFunc.C a)))
    (move : τ (inc (algebraMap (RatFunc C) _ RatFunc.X)) =
      inc (algebraMap (RatFunc C) _ RatFunc.X)^q) :
    ∃ σ : AlgebraicClosure (RatFunc C) ≃+* AlgebraicClosure (RatFunc C),
      ∀ z, inc (σ z) = τ (inc z) := by
  let j := algebraMap (RatFunc C) (AlgebraicClosure (RatFunc C))
  apply transport inc (τ.comp inc)
  · apply rangeAlg (F := RatFunc C)
    apply rangeRat inc ((τ.comp inc).comp j)
    · intro a; exact ⟨j (RatFunc.C a),(fix a).symm⟩
    · exact ⟨(j RatFunc.X)^q,(map_pow inc _ q).trans move.symm⟩
  · apply rangeAlg (F := RatFunc C)
    apply rangeRat (τ.comp inc) (inc.comp j)
    · intro a; exact ⟨j (RatFunc.C a),fix a⟩
    · exact rangePower _ _ (by omega : 0 < q) ⟨j RatFunc.X,move⟩
end II155
