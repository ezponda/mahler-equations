import RayHilbertUpperBound
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing

/-! The coefficient matrices of multiplication over a rational function
field have a single denominator and a single degree bound. -/
namespace ArticleI.Manuscript

open MvPolynomial Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2700000

theorem rayHilbertExtension {K E T J S F : Type} [Field K] [Field E] [Algebra K E]
    [Fintype T] [Fintype J] [Finite S] [Field F] [Algebra (MvPolynomial T K) F]
    [IsFractionRing (MvPolynomial T K) F] [Algebra F E]
    (x : T → E) (agree : ∀ P : MvPolynomial T K,
      algebraMap F E (algebraMap (MvPolynomial T K) F P) = aeval x P)
    (b : Basis J F E) (j₀ : J) (one : b j₀ = 1) (y : S → E) :
    ∃ C : ℕ, ∀ n : ℕ,
      Module.finrank K (Submodule.span K {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z}) ≤
        Fintype.card J * (C*n+1)^(Fintype.card T) := by
  classical
  let P := MvPolynomial T K
  let τ := nonZeroDivisors P
  let I := S × J × J
  let r (k : I) := b.repr (y k.1 * b k.2.2) k.2.1
  obtain ⟨D, clear⟩ := IsLocalization.exist_integer_multiples_of_finite τ r
  choose N read using clear
  have nonzero : aeval x D.val ≠ 0 := by
    rw [← agree]
    apply (map_ne_zero (algebraMap F E)).mpr
    exact (map_ne_zero_iff (algebraMap P F) (IsFractionRing.injective P F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp D.property)
  have step (s : S) (j : J) :
      aeval x D.val * (y s * b j) = ∑ i, aeval x (N (s,i,j)) * b i := by
    have coords := b.sum_repr (y s*b j)
    change (∑ i, r (s,i,j) • b i) = _ at coords
    rw [← coords, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, ← agree (N (s,i,j)), read (s,i,j)]
    rw [Algebra.smul_def, map_mul, agree]
  letI : Fintype S := Fintype.ofFinite S
  let C := max D.val.totalDegree (Finset.univ.sup (fun k : I => (N k).totalDegree))
  have ddeg : D.val.totalDegree ≤ C := le_max_left _ _
  have ndeg (s : S) (i j : J) : (N (s,i,j)).totalDegree ≤ C :=
    (Finset.le_sup (f := fun k : I => (N k).totalDegree) (Finset.mem_univ (s,i,j))).trans (le_max_right _ _)
  exact ⟨C, rayHilbertUpperBound x b j₀ one y D.val nonzero (fun s i j => N (s,i,j)) step C ddeg ndeg⟩

end ArticleI.Manuscript
