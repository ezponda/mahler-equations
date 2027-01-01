import Core.Index125
import Mathlib.RingTheory.Coprime.Lemmas
namespace II126
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [DecompositionMonoid R[X]]
theorem count {J : Type} [Finite J] (P : R[X]) (h : P ≠ 0)
    (Q : J → R[X]) (irr : ∀ i, Irreducible (Q i))
    (distinct : ∀ i j, i ≠ j → ¬ Q i ∣ Q j)
    (factor : ∀ i, Q i ∣ P) {d n : ℕ} (hd : 0 < d)
    (deg : ∀ i, (Q i).natDegree = d) (cap : P.natDegree ≤ n*d) :
    Nat.card J ≤ n := by
  let := Fintype.ofFinite J
  have dvd : (∏ i, Q i) ∣ P := Fintype.prod_dvd_of_isRelPrime
    (fun i j e => (irr i).isRelPrime_iff_not_dvd.mpr (distinct i j e)) factor
  have c := (natDegree_le_of_dvd dvd h).trans cap
  rw [natDegree_prod _ _ (fun i _ => (irr i).ne_zero)] at c
  apply Nat.le_of_mul_le_mul_right _ hd
  simpa [deg,Nat.card_eq_fintype_card] using c
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
theorem orbit {K : Type} [Field K] (f : G →+ H) {A B : AddSubgroup G}
    [Finite A] (h : B ≤ A) (P : R[X]) (hp : P ≠ 0)
    (Q : (A ⧸ B.addSubgroupOf A) → R[X]) (irr : ∀ i, Irreducible (Q i))
    (distinct : ∀ i j, i ≠ j → ¬ Q i ∣ Q j)
    (factor : ∀ i, Q i ∣ P) {d : ℕ} (hd : 0 < d)
    (deg : ∀ i, (Q i).natDegree = d)
    (cap : P.natDegree ≤ Nat.card (A ⊓ f.ker : AddSubgroup G)*d)
    (F : K[X]) (hne : F ≠ 0) (small : F.natDegree ≤ d) (x : K)
    (t : (B ⊓ f.ker : AddSubgroup G) → K) (ht : Function.Injective t)
    (stable : ∀ j, F.eval (x + t j) = 0) :
    (B.map f).relIndex (A.map f) ≤ d := by
  apply le_trans _ small
  exact II125.projectedFiber f h (count P hp Q irr distinct factor hd deg cap) F hne x t ht stable
omit [DecompositionMonoid R[X]] in
theorem pullback (P : R[X]) (σ : R →+* R) (hσ : Function.Injective σ) (Y : R[X]) :
    ((P.map σ).comp Y).natDegree = Y.natDegree * P.natDegree := by
  rw [natDegree_comp,natDegree_map_eq_of_injective hσ,mul_comm]
omit [DecompositionMonoid R[X]] in
theorem translation (P : R[X]) (σ : R ≃+* R) (y : R) :
    ((P.map σ.toRingHom).comp (X + C y)).natDegree = P.natDegree := by
  rw [pullback P _ σ.injective,natDegree_X_add_C,one_mul]
