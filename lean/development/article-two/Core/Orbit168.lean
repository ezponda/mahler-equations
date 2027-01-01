import Core.Prime168
import Core.Return166
import Core.Orbit126
noncomputable section
namespace II168
open Polynomial
open scoped Classical
variable {R G E : Type} [CommRing R] [IsDomain R] [AddCommGroup G] [Field E]

structure Motion (G R E : Type) [AddCommGroup G] [CommRing R] [Field E] where
  ev : Polynomial R →+* E
  T : G → Polynomial R ≃+* Polynomial R
  apply_zero : ∀ P, T 0 P = P
  add : ∀ x y P, T (x+y) P = T x (T y P)
  deg : ∀ x P, (T x P).natDegree = P.natDegree

namespace Motion
variable (D : Motion G R E)

def stab : AddSubgroup G where
  carrier := {g | ∀ P, D.ev (D.T g P) = 0 ↔ D.ev P = 0}
  zero_mem' := by intro P; rw [D.apply_zero]
  add_mem' := by
    intro x y hx hy P
    rw [D.add,hx _,hy _]
  neg_mem' := by
    intro x hx P
    rw [← hx (D.T (-x) P),← D.add,add_neg_cancel,D.apply_zero]

def ideal (x : G) := RingHom.ker (D.ev.comp (D.T x).toRingHom)

omit [IsDomain R] in
theorem same (x y : G) (h : D.ideal x = D.ideal y) : x - y ∈ D.stab := by
  intro P
  have E := SetLike.ext_iff.mp h (D.T (-y) P)
  change D.ev (D.T x (D.T (-y) P)) = 0 ↔ D.ev (D.T y (D.T (-y) P)) = 0 at E
  rwa [← D.add,← D.add,add_neg_cancel,D.apply_zero,← sub_eq_add_neg] at E

omit [IsDomain R] in
theorem inverse (x : G) (P : Polynomial R) : D.T (-x) P = (D.T x).symm P := by
  apply (D.T x).injective
  rw [← D.add,add_neg_cancel,D.apply_zero,RingEquiv.apply_symm_apply]

variable [UniqueFactorizationMonoid (Polynomial R)]
theorem orbit {ι : Type} [Finite ι] (x : ι → G) (P : Polynomial R)
    (pr : Prime P) (ker : ∀ Q, D.ev Q = 0 ↔ P ∣ Q)
    (hd : 0 < P.natDegree) {b : ℕ} (W : Polynomial R) (ne : W ≠ 0)
    (size : W.natDegree ≤ b * P.natDegree) (van : ∀ i, D.ev (D.T (x i) W) = 0) :
    Nat.card (Set.range (D.ideal ∘ x)) ≤ b := by
  let J := Set.range (D.ideal ∘ x)
  choose u hu using fun j : J => j.property
  let Q (j : J) := D.T (-(x (u j))) P
  have H (j : J) : Prime (Q j) ∧ ∀ p, p ∈ j.val ↔ Q j ∣ p := by
    unfold Q
    rw [D.inverse]
    have e : j.val = D.ideal (x (u j)) := (hu j).symm
    rw [e]
    exact shifted D.ev P pr ker _

  apply II126.count W ne Q (fun j => (H j).1.irreducible) _ _
    hd (fun j => D.deg _ _) size
  · intro j k neq dvd
    apply neq
    have d := (H j).1.associated_of_dvd (H k).1 dvd
    apply Subtype.ext
    ext p
    rw [(H j).2,(H k).2]
    exact d.dvd_iff_dvd_left
  · intro j
    rw [← (H j).2]
    have e : j.val = D.ideal (x (u j)) := (hu j).symm
    rw [e]
    exact van _

omit [IsDomain R] [UniqueFactorizationMonoid (Polynomial R)] in
theorem packing {d b : ℕ} (hb : 0 < b) {J : Type} (f : Fin (d+1) × Fin b → J)
    (bound : Nat.card (Set.range f) ≤ b)
    (row : ∀ i j, f i = f j → i.1 = j.1)
    (z : Fin b → E) (inj : Function.Injective z)
    (p : Polynomial E) (ne : p ≠ 0) (deg : p.natDegree ≤ d)
    (root : ∀ i j, f i = f j → p.eval (z i.2 - z j.2) = 0) : False := by
  let L := Set.range f
  let c (i) : L := ⟨f i,Set.mem_range_self i⟩
  choose r hr using fun l : L => l.property
  have eq (i) : f i = f (r (c i)) := (hr (c i)).symm
  let t := p.roots.toFinset
  let u (i) : L × ↥t :=
    (c i,⟨z i.2 - z (r (c i)).2,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (root _ _ (eq i)))⟩)
  have hi : Function.Injective u := by
    intro i j h
    have e : c i = c j := congrArg Prod.fst h
    have v : z i.2 - z (r (c i)).2 = z j.2 - z (r (c j)).2 :=
      congrArg (fun a : L × ↥t => a.2.val) h
    rw [e] at v
    exact Prod.ext (row _ _ (congrArg Subtype.val e)) (inj (sub_left_inj.mp v))
  have ct : Nat.card ↥t ≤ d := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact p.roots.toFinset_card_le.trans ((card_roots' p).trans deg)
  have B := Nat.card_le_card_of_injective u hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin] at B
  exact (Nat.not_lt_of_ge (B.trans (Nat.mul_le_mul bound ct))) (by nlinarith)
