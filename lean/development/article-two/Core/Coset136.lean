import Core.Dense135
namespace II136
open Polynomial
variable {R G K : Type} [CommRing R] [IsDomain R] [AddCommGroup G] [Field K]
theorem closure (ev : G → R[X] →+* K) (P : R[X]) (prime : Prime P)
    (H : AddSubgroup G) (dense : ∀ c : R, (∀ y ∈ H, ev y (C c) = 0) → c = 0)
    (inside : ∀ y ∈ H, ev y P = 0)
    (trans : ∀ x : G, ∃ Q : R[X], ∀ y, ev y Q = ev (x+y) P)
    (neg : ∃ Q : R[X], ∀ y, ev y Q = ev (-y) P) :
    ∃ B : AddSubgroup G, ∀ x, x ∈ B ↔ ev x P = 0 := by
  have extend (Q : R[X]) (h : ∀ y ∈ H, ev y Q = 0) (x : G) (hx : ev x P = 0) : ev x Q = 0 := by
    obtain ⟨A,rfl⟩ := II135.denseSubset (fun y : H => ev y)
      (fun c e => dense c fun y hy => e ⟨y,hy⟩) P prime
      (fun y => inside _ y.property) Q (fun y => h _ y.property)
    rw [map_mul,hx,zero_mul]
  have add (x y : G) (hx : ev x P = 0) (hy : ev y P = 0) : ev (x+y) P = 0 := by
    obtain ⟨Q,hQ⟩ := trans x
    rw [← hQ]
    apply extend Q _ y hy
    intro z hz
    obtain ⟨A,hA⟩ := trans z
    rw [hQ,add_comm,← hA]
    apply extend A _ x hx
    intro w hw
    rw [hA]
    exact inside _ (H.add_mem hz hw)
  have minus (x : G) (hx : ev x P = 0) : ev (-x) P = 0 := by
    obtain ⟨Q,hQ⟩ := neg
    rw [← hQ]
    apply extend Q _ x hx
    intro y hy
    rw [hQ]
    exact inside _ (H.neg_mem hy)
  exact ⟨{ carrier := {x | ev x P = 0}
           zero_mem' := inside 0 H.zero_mem
           add_mem' := fun {x y} => add x y
           neg_mem' := fun {x} => minus x }, fun _ => Iff.rfl⟩
section
open MvPolynomial
variable {I : Type}
theorem concrete (P : MvPolynomial (Option I) K) (irr : Irreducible P)
    (H : AddSubgroup (Option I → K))
    (dense : ∀ c : MvPolynomial I K, (∀ y ∈ H, MvPolynomial.eval (y ∘ some) c = 0) → c = 0)
    (inside : ∀ y ∈ H, MvPolynomial.eval y P = 0) :
    ∃ B : AddSubgroup (Option I → K), ∀ x, x ∈ B ↔ MvPolynomial.eval x P = 0 := by
  let e := optionEquivLeft K I
  let E := fun x : Option I → K => (MvPolynomial.eval x).comp e.symm.toRingEquiv.toRingHom
  have act (x : Option I → K) (F : MvPolynomial (Option I) K) :
      E x (e F) = MvPolynomial.eval x F := by simp [E]
  have const (x : Option I → K) (c : MvPolynomial I K) :
      E x (Polynomial.C c) = MvPolynomial.eval (x ∘ some) c := by
    induction c using MvPolynomial.induction_on with
    | C a => simp [E,e,optionEquivLeft_symm_C_C]
    | add f g h l => rw [map_add,map_add,h,l,map_add]
    | mul_X f i h =>
      rw [map_mul,map_mul,h,map_mul]
      simp [E,e,optionEquivLeft_symm_C_X]
  have pr : Prime (e P) := irreducible_iff_prime.mp ((MulEquiv.irreducible_iff e).mpr irr)
  have D (c) (h : ∀ y ∈ H, E y (Polynomial.C c) = 0) : c = 0 := by
    apply dense
    intro y hy
    rw [← const]
    exact h y hy
  have T (x : Option I → K) : ∃ Q, ∀ y, E y Q = E (x+y) (e P) := by
    refine ⟨e (II127.tr x P),fun y => ?_⟩
    rw [act,act,II127.evalTr,add_comm]
  have N : ∃ Q, ∀ y, E y Q = E (-y) (e P) := by
    refine ⟨e (MvPolynomial.aeval (fun i => -MvPolynomial.X i) P),fun y => ?_⟩
    rw [act,act,II134.sub]
    simp; rfl
  obtain ⟨B,h⟩ := closure E (e P) pr H D
    (fun y hy => (act y P).trans (inside y hy)) T N
  exact ⟨B,fun x => by rw [h,act]⟩
end
open MvPolynomial
variable {I : Type} [Infinite K]
noncomputable def translate (z : I → K) : MvPolynomial I K ≃+* MvPolynomial I K where
  toFun := II127.tr z
  invFun := II127.tr (-z)
  left_inv F := MvPolynomial.funext fun x => by rw [II127.evalTr,II127.evalTr,neg_add_cancel_right]
  right_inv F := MvPolynomial.funext fun x => by rw [II127.evalTr,II127.evalTr,add_neg_cancel_right]
  map_mul' := map_mul _
  map_add' := map_add _
theorem coset (P : MvPolynomial (Option I) K) (irr : Irreducible P)
    (H : AddSubgroup (Option I → K))
    (dense : ∀ c : MvPolynomial I K, (∀ y ∈ H, MvPolynomial.eval (y ∘ some) c = 0) → c = 0)
    (z : Option I → K) (inside : ∀ y ∈ H, MvPolynomial.eval (y+z) P = 0) :
    Irreducible (II127.tr z P) ∧ ∃ B : AddSubgroup (Option I → K),
      ∀ x, x ∈ B ↔ MvPolynomial.eval (x+z) P = 0 := by
  have ir : Irreducible (II127.tr z P) := (MulEquiv.irreducible_iff (translate z)).mpr irr
  obtain ⟨B,h⟩ := concrete _ ir H dense (fun y hy => by rw [II127.evalTr]; exact inside y hy)
  exact ⟨ir,B,fun x => by rw [h,II127.evalTr]⟩
