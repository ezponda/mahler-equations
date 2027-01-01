import ArticleOne.I4ContactoCross
import Exact.SlopeSample
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι] {h d : ℕ}
def emptyList : Empty → Series := Empty.elim
lemma emptyShort {u : Series} (t : u ∈ slowSpace emptyList h 0) : shortZ h u := by
  obtain ⟨P,deg,rfl⟩ := t
  rw [← germValue]
  have e : toGerm P = C ((toGerm P).coeff 0) :=
    zeroPartials (fun i => isEmptyElim i)
  rw [e,eval_C]
  exact germBudget deg _

def linearClearing (p : ℕ) (f : ι → Series) :=
  ∃ c : ℕ, ∀ n : ℕ, ∀ g : Rot p, g^(p^n) = 1 → ∃ E, clearsAt g f (c*p^n) E

theorem zeroReplacement (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) (clear : linearClearing x.val f) (d : ℕ) :
    ∃ B : ℕ, ∀ h n : ℕ, ∀ P : GermPoly ι, limited (d+1) P → budget h P →
      (topSet (d+1) P).Nonempty → eval f P ∈ precision n →
      ∃ (H : ℕ) (Q : GermPoly ι), H+1 ≤ B*(h+1) ∧ Q ≠ 0 ∧ limited (d+1) Q ∧
        budget H Q ∧ (topSet (d+1) Q).card < (topSet (d+1) P).card ∧
        eval f Q ∈ precision n := by
  obtain ⟨J,cross⟩ := zeroCross hs x f sol fix li
  obtain ⟨c,upper⟩ := clear
  refine ⟨2 + c*x.val^J*x.val*2*(d+1),?_⟩
  intro h n P bd pr active v
  obtain ⟨r,lt,le⟩ := powerWindow (hs _ x.property).two_le (show 0 < h+h+1 by omega)
  obtain ⟨m,hm⟩ := active
  obtain ⟨g,ge,good⟩ := cross (J+r) (by omega) h (by rw [Nat.add_sub_cancel_left]; omega)
    d P bd pr m hm
  obtain ⟨E,fast⟩ := upper (J+r) g ge
  have slow : clearsAt g emptyList 0 1 :=
    ⟨one_ne_zero,⟨1,by simp,by simp⟩,fun i => isEmptyElim i⟩
  have price : priced emptyList h 0 P := fun i => shortSlow (pr i) _
  let u := (1 : Series)^0 * E^(d+1)
  have nz : u ≠ 0 := mul_ne_zero (pow_ne_zero _ one_ne_zero) (pow_ne_zero _ fast.1)
  refine ⟨_,C u * crossTwist g f P m,?_,mul_ne_zero (C_ne_zero.mpr nz) good,
    clearLimited (crossLimited g f bd) _,fun i => emptyShort (crossCost price bd slow fast m i),
    lt_of_le_of_lt (card_le_card (clearTop _ _ _)) (crossSmaller g f bd hm),crossPrecision g m u v⟩
  have up : x.val^r ≤ x.val*(2*(h+1)) :=
    le.trans (Nat.mul_le_mul_left _ (by omega))
  have t := Nat.mul_le_mul_right (d+1) (Nat.mul_le_mul_left (c*x.val^J) up)
  rw [pow_add]
  ring_nf at t ⊢
  omega
