import Lattices.Hunt
noncomputable section
namespace ShortB
open Filter Topology MvPolynomial

def Testing (E : Type) [Field E] [Algebra E ℂ] (p : ℕ → ℕ) (z : ℂ) : Prop :=
  ∀ (w : ℕ) (I : Fin w → Set ℕ) (n : Fin w → ℕ), (∀ i, allowed p (I i)) →
    (∀ i, 0 < n i) → Tested E (fun k => vals (fun i => prior p (I i) k) n z)
        (fun k => z^(p k))

variable {E : Type} [Field E] [Algebra E ℂ] {z : ℂ}
def Free (E : Type) [Field E] [Algebra E ℂ] (p : ℕ → ℕ) (z : ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (I : ι → Set ℕ) (n : ι → ℕ),
    (∀ i, allowed p (I i)) → (∀ i, 0 < n i) →
    LinearIndependent E (fun i => column E (I i) (n i)) →
    AlgebraicIndependent E (vals I n z)

theorem free_of_tests [CharZero E] {p : ℕ → ℕ} (pr : ∀ k, (p k).Prime)
    (strict : StrictMono p) (gr : ∀ k, (k+1)*p k < p (k+1))
    (nz : z ≠ 0) (lt : ‖z‖ < 1) (tests : Testing E p z) : Free E p z := by
  intro ι ft I n ok pos li
  let e := Fintype.equivFin ι
  have g := independence_of_tests nz lt pr strict gr (I ∘ e.symm) (n ∘ e.symm)
    (fun i => ok _) (li.comp _ e.symm.injective)
    (tests _ _ _ (fun i => ok _) (fun i => pos _))
  have eq : vals (I ∘ e.symm) (n ∘ e.symm) z ∘ e = vals I n z := by
    funext j
    simp [vals]
  exact eq ▸ g.comp e e.injective

theorem both_of_free {p : ℕ → ℕ} (free : Free E p z) : Both E p z := by
  constructor
  · intro w I ok sep
    exact free _ I (fun _ => 1) ok (fun _ => one_pos) (distinct_labels I sep)
  · intro I ok w n pos inj
    have h := free _ (fun _ => I) n (fun _ => ok) pos (distinct_powers _ _ pos inj)
    have eq : vals (fun _ => I) n z = fun i => value I 1 (z^(n i)) :=
      funext fun i => value_dilate I (pos i) _
    rwa [eq] at h
end ShortB
