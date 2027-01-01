import Exact.RowCount

/-! Products of actual private differences enter the division with
bounded weight. The identity block has index zero. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {A Y X : Type} [CommRing A] [Algebra K A] [Fintype Y] [Fintype X]
variable {z : A} {y : Y → A} {x : X → A} {w : X → ℕ} {a b : A} {m n W : ℕ}

def lowStrip (z : A) (y : Y → A) (x : X → A) (w : X → ℕ) (n : ℕ) :=
  strip z y x 0 0 (fun v => mass w v ≤ n)

theorem lowOne (n : ℕ) : (1:A) ∈ lowStrip z y x w n :=
  stripOne _ _ _ (by simp [mass])

theorem lowVariable (hw : ∀ i, w i ≤ W) (i : X) : x i ∈ lowStrip z y x w W := by
  let v (j : X) := if i = j then 1 else 0
  have e : powers x v = x i := by
    rw [powers,prod_eq_single i]
    · simp [v]
    · intro j _ ne; simp [v,Ne.symm ne]
    · simp
  have h : mass w v ≤ W := by
    rw [mass,sum_eq_single i]
    · simpa [v] using hw i
    · intro j _ ne;simp [v,Ne.symm ne]
    · simp
  have u := stripTerm (z:=z) (y:=y) (x:=x) (u:=0) (p:=fun b => mass w b ≤ W)
    (le_refl 0) (fun _ => le_refl 0) h
  simpa [lowStrip,e,show powers y 0 = 1 by simp [powers]] using u

theorem lowMul (g : a ∈ lowStrip z y x w m) (h : b ∈ lowStrip z y x w n) :
    a*b ∈ lowStrip z y x w (m+n) :=
  stripMul (H:=0) (h:=0) (D:=0) (d:=0) (p:=fun v => mass w v ≤ m) (q:=fun v => mass w v ≤ n) (r:=fun v => mass w v ≤ m+n) g h (fun u hu v hv => by rw [massAdd];exact Nat.add_le_add hu hv)

theorem lowPower (g : a ∈ lowStrip z y x w n) (i : ℕ) :
    a^i ∈ lowStrip z y x w (i*n) := by
  induction i with
  | zero => rw [pow_zero];exact lowOne _
  | succ i ih => rw [pow_succ,Nat.succ_mul];exact lowMul ih g

theorem lowProduct {δ : Type} [Fintype δ] (f : δ → A) (g : ∀ i, f i ∈ lowStrip z y x w W)
    (v : δ → ℕ) (h : ∀ i, v i ≤ m) :
    powers f v ∈ lowStrip z y x w (Fintype.card δ*m*W) := by
  have b (s : Finset δ) : (∏ i ∈ s, f i ^ v i) ∈ lowStrip z y x w (s.card*m*W) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty];exact lowOne _
    | @insert i t hi ih =>
      have u : f i ^ v i ∈ lowStrip z y x w (m*W) := by
        apply Submodule.span_mono _ (lowPower (g i) (v i))
        rintro a ⟨j,hj,e,he,q,hq,rfl⟩
        exact ⟨j,hj,e,he,q,hq.trans (Nat.mul_le_mul_right _ (h i)),rfl⟩
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_mul,add_comm]
      exact lowMul u ih
  simpa only [card_univ,powers] using b univ

def differences {k r : ℕ} (x : Blocks (k+1) r → A) (i : Blocks k r) :=
  x (i.1.succ,i.2) - x (0,i.2)

theorem privateProduct {k r : ℕ} {x : Blocks (k+1) r → A}
    {w : Blocks (k+1) r → ℕ} (hw : ∀ i, w i ≤ W)
    (v : Blocks k r → ℕ) (h : ∀ i, v i ≤ m) :
    powers (differences x) v ∈ lowStrip z y x w (Fintype.card (Blocks k r)*m*W) :=
  lowProduct (differences x) (fun i => (lowStrip z y x w W).sub_mem
    (lowVariable hw (i.1.succ,i.2)) (lowVariable hw (0,i.2))) v h

theorem lowStart {N j : ℕ} {p : (X → ℕ) → Prop} (hj : j ≤ N)
    (g : b ∈ lowStrip z y x w n) :
    z^j*b ∈ strip z y x N 0 (standard w p n n) := by
  have t := stripScale (q:=standard w p n n) g (u:=0) hj
    (fun _ => le_refl 0) (fun _ le => ⟨le,Or.inr le⟩)
  simpa [show powers y 0 = 1 by simp [powers]] using t
end ArticleI
