import ArticleOne.I4DispersaBridge
import Mathlib.RingTheory.MvPolynomial.Homogeneous
noncomputable section
namespace I4Dispersa
open Finset
open MvPolynomial
open scoped Cardinal
variable {k ι : Type} [Field k] {j : ℕ}

def homogeneousPoly (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k) : MvPolynomial ι k :=
  ∑ u ∈ a, C (c u) * ∏ i, X (u i)

theorem formNZ (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (h : (j.factorial : k) ≠ 0) (size : (j : Cardinal) ≤ Cardinal.mk k)
    (ne : homogeneousPoly a c ≠ 0) :
    ∃ V, form a c V ≠ 0 := by
  by_contra! hz
  apply ne
  have hom : (homogeneousPoly a c).IsHomogeneous j := by
    apply IsHomogeneous.sum
    intro u _
    have hp := IsHomogeneous.prod univ (fun i => (X (u i) : MvPolynomial ι k))
      (fun _ => 1) (fun i _ => isHomogeneous_X _ _)
    simpa using (isHomogeneous_C ι (c u)).mul hp
  apply hom.eq_zero_of_forall_eval_eq_zero_of_le_card _ size
  intro r
  simpa [form,fun u => diagonal u r h,homogeneousPoly] using hz (fun _ => r)
end I4Dispersa
