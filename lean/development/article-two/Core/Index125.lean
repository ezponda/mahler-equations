import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots
namespace II125
open AddSubgroup
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
theorem tower {B A : AddSubgroup G} (h : B ≤ A) :
    Nat.card B * B.relIndex A = Nat.card A := by
  simpa only [relIndex_bot_left] using
    (relIndex_mul_relIndex ⊥ B A bot_le h)
theorem fibers (f : G →+ H) (A : AddSubgroup G) :
    Nat.card (A ⊓ f.ker : AddSubgroup G) * Nat.card (A.map f) = Nat.card A := by
  rw [← relIndex_ker,← inf_relIndex_left]
  exact tower inf_le_left
theorem projection (f : G →+ H) {A B : AddSubgroup G} [Finite A] (h : B ≤ A) :
    Nat.card (A ⊓ f.ker : AddSubgroup G) * (B.map f).relIndex (A.map f) =
    Nat.card (B ⊓ f.ker : AddSubgroup G) * B.relIndex A := by
  let : Finite B := Set.Finite.subset (Set.toFinite (A : Set G)) h
  let : Finite (B.map f) := Set.Finite.image f (Set.toFinite (B : Set G))
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B.map f))
  rw [mul_left_comm, tower (map_mono h), fibers,← mul_assoc,
    mul_comm (Nat.card (B.map f)),fibers,tower h]
theorem bound (f : G →+ H) {A B : AddSubgroup G} [Finite A] (h : B ≤ A)
    {d : ℕ} (a : B.relIndex A ≤ Nat.card (A ⊓ f.ker : AddSubgroup G))
    (b : Nat.card (B ⊓ f.ker : AddSubgroup G) ≤ d) :
    (B.map f).relIndex (A.map f) ≤ d := by
  let : Finite (A ⊓ f.ker : AddSubgroup G) :=
    Set.Finite.subset (Set.toFinite (A : Set G)) (show (A ⊓ f.ker : AddSubgroup G) ≤ A from inf_le_left)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := (A ⊓ f.ker : AddSubgroup G)))
  rw [projection f h, mul_comm _ d]; exact Nat.mul_le_mul b a
theorem rootBound {K : Type} [Field K] (P : Polynomial K) (hp : P ≠ 0)
    (J : AddSubgroup G) (y : J → K) (free : Function.Injective y)
    (stable : ∀ j, P.eval (y j) = 0) : Nat.card J ≤ P.natDegree := by
  classical
  let t := P.roots.toFinset
  have ht (j : J) : y j ∈ t :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (stable j))
  let u : J → t := fun j => ⟨y j,ht j⟩
  have hu : Function.Injective u := fun _ _ h => free (congrArg Subtype.val h)
  exact (Nat.card_le_card_of_injective u hu).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; exact P.roots.toFinset_card_le.trans (Polynomial.card_roots' P))
theorem projectedFiber {K : Type} [Field K] (f : G →+ H) {A B : AddSubgroup G}
    [Finite A] (h : B ≤ A) (a : B.relIndex A ≤ Nat.card (A ⊓ f.ker : AddSubgroup G))
    (P : Polynomial K) (hp : P ≠ 0) (x : K)
    (t : (B ⊓ f.ker : AddSubgroup G) → K) (ht : Function.Injective t)
    (stable : ∀ j, P.eval (x + t j) = 0) :
    (B.map f).relIndex (A.map f) ≤ P.natDegree :=
  bound f h a (rootBound P hp _ (fun j => x + t j)
    (fun _ _ e => ht (add_left_cancel e)) stable)
