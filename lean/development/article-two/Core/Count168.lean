import Core.Orbit168
import Core.Cover168
import Core.Pure168
noncomputable section
namespace II168
open Polynomial
open scoped Classical
variable {R G E : Type} [CommRing R] [IsDomain R] [AddCommGroup G] [Field E]
    {Ω I : Type} [Field Ω] [IsAlgClosed Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

def level (F : G →+ G) (n : ℕ) : AddSubgroup G where
  carrier := {x | F^[n] x = 0}
  zero_mem' := Function.iterate_fixed F.map_zero _
  add_mem' := by
    intro x y hx hy
    have H (k : ℕ) : F^[k] (x+y) = F^[k] x + F^[k] y := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]
    change F^[n] (x+y) = 0
    rw [H,show F^[n] x = 0 from hx,show F^[n] y = 0 from hy,add_zero]
  neg_mem' := by
    intro x hx
    have H (k : ℕ) : F^[k] (-x) = -F^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_neg]
    change F^[n] (-x) = 0
    rw [H,show F^[n] x = 0 from hx,neg_zero]

theorem nested (F : G →+ G) : Monotone (level F) := by
  intro i j h x hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change F^[i+k] x = 0
  rw [Nat.add_comm,Function.iterate_add_apply,show F^[i] x = 0 from hx,
    Function.iterate_fixed F.map_zero]

namespace Motion
variable (D : Motion G R E) (F : G →+ G)
def Pull (D : Motion G R E) (F : G →+ G) (l : ℕ) :=
  ∀ P : Polynomial R, 0 < P.natDegree →
    ∃ Q : Polynomial R, Q.natDegree = l * P.natDegree ∧
      ∀ k, D.ev (D.T (F k) P) = 0 → D.ev (D.T k Q) = 0

omit [IsDomain R] in
theorem iterate (pull : D.Pull F l) (P : Polynomial R) (hd : 0 < P.natDegree)
    (van : D.ev P = 0) (n : ℕ) :
    ∃ Q : Polynomial R, Q.natDegree = l^n * P.natDegree ∧
      ∀ x ∈ level F n, D.ev (D.T x Q) = 0 := by
  induction n with
  | zero =>
    refine ⟨P,by simp,fun x hx => ?_⟩
    rw [show x = 0 from hx,D.apply_zero,van]
  | succ n ih =>
    obtain ⟨Q,hQ,z⟩ := ih
    obtain ⟨U,hU,u⟩ := pull Q (hQ.symm ▸ Nat.mul_pos (pow_pos hp.out.pos n) hd)
    refine ⟨U,by rw [hU,hQ,pow_succ',mul_assoc],fun x hx => u x (z _ ?_)⟩
    change F^[n+1] x = 0 at hx
    exact hx

variable [UniqueFactorizationMonoid (Polynomial R)]
theorem projected (inj : Function.Injective (D.ev.comp Polynomial.C))
    (dep : ∃ P, P ≠ 0 ∧ D.ev P = 0)
    (pull : D.Pull F l) (π : G →+ (I → Ω))
    (dense : ∀ P : MvPolynomial I Ω,
      (∀ n, ∀ x ∈ level F n, MvPolynomial.eval (π x) P = 0) → P = 0)
    (V : AddSubgroup G) (p : V →+ Ω) (null : ∀ x : V, π x.val = 0)
    (σ : Ω ≃+* Ω) (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0)
    (lift : ∀ x : V, ∀ y : Ω, a*σ y + b*(σ y)^l = p x →
      ∃ z : V, p z = y ∧ F z.val = x.val)
    (ι : Ω →+* E)
    (fiber : ∀ x : V, ∀ Q, D.ev (D.T x.val Q) =
      (Q.map (D.ev.comp Polynomial.C)).eval (D.ev X + ι (p x))) :
    ∀ P : MvPolynomial I Ω, (∀ x ∈ D.stab, MvPolynomial.eval (π x) P = 0) → P = 0 := by
  obtain ⟨P,pr,hd,ker⟩ := equation D.ev inj dep
  have van := (ker P).mpr dvd_rfl
  apply cover π (level F) (nested F) D.stab P.natDegree _ dense
  intro n x hx
  by_contra! sep
  obtain ⟨W,hW,vanW⟩ := D.iterate F pull P hd van n
  obtain ⟨u,hu,free⟩ := pureLift F V p σ a b ha hb lift n
  let z (i : Fin (P.natDegree+1) × Fin (l^n)) : G := x i.1 + (u i.2).val
  have hz (i) : z i ∈ level F n := (level F n).add_mem (hx _) (hu _)
  have ne : W ≠ 0 := by
    intro e
    have d := Nat.mul_pos (pow_pos hp.out.pos n) hd
    rw [← hW,e,natDegree_zero] at d
    omega
  have bound := D.orbit z P pr ker hd W ne hW.le (fun i => vanW _ (hz i))
  have row (i j) (h : (D.ideal ∘ z) i = (D.ideal ∘ z) j) : i.1 = j.1 := by
    by_contra neq
    apply sep _ _ neq
    refine ⟨z i - z j,D.same _ _ h,?_⟩
    simp [z,null]
  let L := P.map (D.ev.comp Polynomial.C)
  let A := L.comp (X + Polynomial.C (D.ev X))
  have deg : A.natDegree = P.natDegree := by
    unfold A
    rw [natDegree_comp,natDegree_X_add_C, mul_one]
    exact natDegree_map_eq_of_injective inj P
  have nz : A ≠ 0 := by
    intro e
    rw [← deg,e,natDegree_zero] at hd
    omega
  apply packing (pow_pos hp.out.pos n) _ bound row (fun k => ι (p (u k)))
    (ι.injective.comp free) A nz deg.le
  intro i j h
  have H := D.same _ _ h
  have e : z i - z j = (u i.2 - u j.2).val := by
    unfold z
    rw [row _ _ h,add_sub_add_left_eq_sub]
    rfl
  rw [e] at H
  have E := (H P).mpr van
  rw [fiber,map_sub,map_sub] at E
  unfold A
  rw [eval_comp,eval_add,eval_X,eval_C,add_comm]
  exact E
end Motion
end II168
