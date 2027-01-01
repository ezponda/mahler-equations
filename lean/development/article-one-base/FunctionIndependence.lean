import ArticleStatements
import Exact.Transfer

/-! Specialization on infinitely many points implies functional
independence over the polynomial coefficient ring. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {I : Type}

def polyCoeff : Polynomial K →ₐ[K] Series := Polynomial.coeToPowerSeries.algHom K

theorem polyCoeff_coe (p : Polynomial K) : polyCoeff p = (p : Series) := by
  apply PowerSeries.ext
  intro n
  simp [polyCoeff]

theorem evalCoefficients (α : K) :
    Polynomial.eval₂RingHom embed (embed α) =
      embed.comp (Polynomial.evalRingHom α) := by
  apply RingHom.ext; intro p
  exact Polynomial.eval₂_hom _ _

def functionEval (f : I → Series) : MvPolynomial I (Polynomial K) →+* Series :=
  eval₂Hom polyCoeff.toRingHom f

theorem specializeFunction {f : I → Series} {y : I → ℂ} {α : K}
    (val : Values f α y) (P : MvPolynomial I (Polynomial K)) :
    HasSum (term (functionEval f P) (embed α))
      (eval₂Hom (Polynomial.eval₂RingHom embed (embed α)) y P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [show functionEval f (C p) = (p : Series) by simp [functionEval,polyCoeff_coe],
       eval₂Hom_C]
    rw [evalCoefficients]
    exact polynomialSum p α
  | add p q hp hq =>
    rw [map_add,map_add]
    exact (hp.add hq).congr_fun fun n => by simp [term,add_mul]
  | mul_X p i hp =>
    rw [map_mul,map_mul,show functionEval f (X i) = f i by simp [functionEval],eval₂Hom_X']
    exact productSum hp (val i)

theorem functionIndependentFromValues {f : I → Series} (points : Set K)
    (inf : points.Infinite)
    (v : ∀ α ∈ points, ∃ y, Values f α y ∧ AlgebraicIndependent K y) :
    Function.Injective (functionEval f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P van
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply inf.mono
  intro α hα
  obtain ⟨y,hy,ai⟩ := v α hα
  let Q := MvPolynomial.map (Polynomial.evalRingHom α) P
  have sum := specializeFunction hy P
  rw [van] at sum
  have zv : eval₂Hom (Polynomial.eval₂RingHom embed (embed α)) y P = 0 := by
    apply sum.unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    funext n
    simp [term]
  have ev : aeval y Q = eval₂Hom (Polynomial.eval₂RingHom embed (embed α)) y P := by
    rw [show eval₂Hom (Polynomial.eval₂RingHom embed (embed α)) y P = eval₂ (Polynomial.eval₂RingHom embed (embed α)) y P from rfl,evalCoefficients]
    simp [Q, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,embed]
  have zQ : Q = 0 := algebraicIndependent_iff.mp ai _ (ev.trans zv)
  have := congrArg (fun p : MvPolynomial I K => AddMonoidAlgebra.coeff p m) zQ
  simpa [Q,Polynomial.IsRoot,coeff_map] using this

end ArticleI

namespace ArticleI
open scoped Classical
variable {I : Type} [Fintype I]

theorem functionIndependentReciprocal {S : Alphabet} {f : I → Series}
    (points : ∀ b : ℕ, 2 ≤ b → AtPoint S (1/(b:K)))
    (sol : ∀ i, SolutionOn S (f i)) (ind : LinearIndependent K (cl ∘ f)) :
    Function.Injective (functionEval f) := by
  let x (n : ℕ) := 1 / ((n+2 : ℕ) : K)
  have xin : Function.Injective x := by
    intro m n e
    unfold x at e
    simp only [one_div,inv_inj] at e
    exact Nat.add_right_cancel (Nat.cast_injective e)
  apply functionIndependentFromValues (Set.range x) (Set.infinite_range_of_injective xin)
  rintro _ ⟨n,rfl⟩
  have two : 2 ≤ n+2 := by omega
  have atPt := points (n+2) two
  obtain ⟨y,vy,_⟩ := (atPt I f sol).2
  exact ⟨y,vy,((atPointIff (reciprocalDisc two)).mp atPt) I f sol ind y vy⟩

theorem functionIndependentPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {f : I → Series} (sol : ∀ i, SolutionOn {p,q} (f i))
    (ind : LinearIndependent K (cl ∘ f)) : Function.Injective (functionEval f) :=
  functionIndependentReciprocal
    (fun _ hb => MixedBaseMahler.twoPrimes p q hp hq ne _ (reciprocalDisc hb)) sol ind
end ArticleI
