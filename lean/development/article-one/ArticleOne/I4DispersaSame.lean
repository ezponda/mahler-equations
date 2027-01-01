import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
variable {P R : Type} [AddCommGroup P] [CommRing R] [IsDomain R]

theorem identity (inputs : Finset (P × R)) (outputs : Finset R)
    (E : P →+ R) (W : R) (hw : W ≠ 0)
    (size : outputs.card < inputs.card)
    (bound : ∀ x ∈ inputs, E x.1 - W*x.2 ∈ outputs) :
    ∃ x ∈ inputs, ∃ y ∈ inputs, x.1-y.1 ≠ 0 ∧ E (x.1-y.1) = W*(x.2-y.2) := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f := fun x => E x.1 - W*x.2) (fun x hx => bound x hx)
  refine ⟨x,hx,y,hy,?_,?_⟩
  · intro h
    have e := sub_eq_zero.mp h
    rw [e] at eq
    exact ne (Prod.ext e (mul_left_cancel₀ hw (sub_right_injective eq)))
  · rw [map_sub, mul_sub]
    linear_combination (norm := abel) eq

theorem sameAux (inputs : Finset (P × R)) (outputs : Finset R)
    (E : P →+ R) (W : R) (hw : W ≠ 0)
    (size : outputs.card < inputs.card)
    (bound : ∀ x ∈ inputs, E x.1 - W*x.2 ∈ outputs)
    (ev : R →+* ℂ) (Q : ℂ) (hq : Q ≠ 0)
    (Z : P → ℂ) (comm : ∀ p, ev (E p) = Q * Z p)
    (z : P → ℕ → ℂ) (N m : ℕ)
    (contact : ∀ x ∈ inputs, ∀ y ∈ inputs, x.1-y.1 ≠ 0 →
      ∃ i ≤ N/2, z (x.1-y.1) i ≠ 0)
    (res : ∀ p i, z p i ≠ 0 → m ∣ i)
    (tail : ∀ x ∈ inputs, ∀ y ∈ inputs, ∀ w ≤ N/2, z (x.1-y.1) w ≠ 0 →
      (∀ i < w+m, i ≠ w → z (x.1-y.1) i = 0) → Z (x.1-y.1) ≠ 0) :
    ev W ≠ 0 ∧ ∃ x ∈ inputs, ∃ y ∈ inputs, ev (x.2-y.2) ≠ 0 ∧
      Q * Z (x.1-y.1) = ev W * ev (x.2-y.2) := by
  classical
  obtain ⟨x,hx,y,hy,ne,e⟩ := identity inputs outputs E W hw size bound
  obtain ⟨i,hi,hn⟩ := contact x hx y hy ne
  let p := x.1-y.1
  have hex : ∃ w, z p w ≠ 0 := ⟨i,hn⟩
  let w := Nat.find hex
  have hwz : z p w ≠ 0 := Nat.find_spec hex
  have nz := tail x hx y hy w ((Nat.find_min' hex hn).trans hi) hwz (by
    intro j hj hne
    by_contra h
    have le : w ≤ j := Nat.find_min' hex h
    have div := Nat.dvd_sub (res p j h) (res p w hwz)
    have := Nat.le_of_dvd (show 0 < j-w by omega) div
    omega)
  have he := congrArg ev e
  rw [comm, map_mul] at he
  have prod : ev W * ev (x.2-y.2) ≠ 0 := he ▸ mul_ne_zero hq nz
  exact ⟨left_ne_zero_of_mul prod,x,hx,y,hy,right_ne_zero_of_mul prod,he⟩
end I4Dispersa
