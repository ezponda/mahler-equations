import Exact.Degrees

/-! Section 7.4. Polynomial representatives in an arbitrary commutative
K-algebra, in particular the quotient by the private equations. -/
noncomputable section
namespace ArticleI
open Finset
variable {A Y X : Type} [CommRing A] [Algebra K A] [Fintype Y] [Fintype X]

def powers (x : X → A) (v : X → ℕ) := ∏ i, x i ^ v i
def mass (w v : X → ℕ) := ∑ i, w i * v i

omit [Algebra K A] in
theorem powersAdd (x : X → A) (v u : X → ℕ) :
    powers x (v+u) = powers x v * powers x u := by simp [powers,pow_add,prod_mul_distrib]

theorem massAdd (w v u : X → ℕ) : mass w (v+u) = mass w v + mass w u := by
  simp [mass,mul_add,sum_add_distrib]

def strip (z : A) (y : Y → A) (x : X → A) (H D : ℕ) (p : (X → ℕ) → Prop) :=
  Submodule.span K {a : A | ∃ j ≤ H, ∃ u : Y → ℕ, (∀ i, u i ≤ D) ∧
    ∃ v, p v ∧ a = z^j*powers y u*powers x v}

variable {z : A} {y : Y → A} {x : X → A} {H D h d : ℕ}
variable {p q : (X → ℕ) → Prop} {a b : A}

theorem stripTerm {j : ℕ} {u : Y → ℕ} {v : X → ℕ} (hj : j ≤ H)
    (hu : ∀ i, u i ≤ D) (hv : p v) :
    z^j*powers y u*powers x v ∈ strip z y x H D p :=
  Submodule.subset_span ⟨j,hj,u,hu,v,hv,rfl⟩

theorem stripMap (g : a ∈ strip z y x H D p) (L : Submodule K A)
    (f : ∀ j ≤ H, ∀ u : Y → ℕ, (∀ i, u i ≤ D) →
      ∀ v, p v → b*(z^j*powers y u*powers x v) ∈ L) :
    b*a ∈ L := by
  induction g using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,hj,u,hu,v,hv,rfl⟩ := ha
    exact f j hj u hu v hv
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add];exact L.add_mem i j
  | smul c _ _ i => rw [mul_smul_comm];exact L.smul_mem c i

theorem stripShift (g : a ∈ strip z y x H D p)
    {j : ℕ} {u : Y → ℕ} {v : X → ℕ} (hj : j ≤ h)
    (hu : ∀ i, u i ≤ d) (hv : ∀ r, p r → q (v+r)) :
    z^j*powers y u*powers x v*a ∈ strip z y x (h+H) (d+D) q := by
  apply stripMap g
  intro l hl m hm n hn
  have t := stripTerm (z:=z) (y:=y) (x:=x) (Nat.add_le_add hj hl)
    (u:=u+m) (fun i => Nat.add_le_add (hu i) (hm i)) (hv n hn)
  rw [pow_add,powersAdd,powersAdd] at t
  convert t using 1
  ring

theorem stripScale (g : a ∈ strip z y x H D p)
    {j : ℕ} {u : Y → ℕ} (hj : j ≤ h) (hu : ∀ i, u i ≤ d)
    (hp : ∀ v, p v → q v) :
    z^j*powers y u*a ∈ strip z y x (h+H) (d+D) q := by
  have t := stripShift (q:=q) g (v:=0) hj hu (by simpa using hp)
  simpa [show powers x 0 = 1 by simp [powers]] using t

theorem stripMul (g : a ∈ strip z y x H D p) {r : (X → ℕ) → Prop}
    (f : b ∈ strip z y x h d q) (e : ∀ v, p v → ∀ u, q u → r (v+u)) :
    a*b ∈ strip z y x (H+h) (D+d) r := by
  rw [mul_comm]
  apply stripMap g
  intro j hj u hu v hv
  rw [mul_comm]
  exact stripShift f hj hu (e v hv)

theorem stripOne (z : A) (y : Y → A) (x : X → A) {p : (X → ℕ) → Prop} (hp : p 0) :
    (1:A) ∈ strip z y x 0 0 p := by
  simpa [powers] using stripTerm (z:=z) (y:=y) (x:=x) (u:=0) (le_refl 0)
    (fun _ => le_refl 0) hp
end ArticleI
