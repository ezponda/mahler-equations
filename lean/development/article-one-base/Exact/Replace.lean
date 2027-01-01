import Exact.Strips

/-! Division without denominators. A single block replacement reduces
the integral private weight while its coefficient costs add. -/
noncomputable section
namespace ArticleI
variable {A Y X : Type} [CommRing A] [Algebra K A] [Fintype Y] [Fintype X]
variable {z : A} {y : Y → A} {x : X → A} {H D h d : ℕ}
variable {p : (X → ℕ) → Prop} {w : X → ℕ} {a b : A}

def standard (w : X → ℕ) (p : (X → ℕ) → Prop) (B n : ℕ) (v : X → ℕ) :=
  mass w v ≤ B ∧ (p v ∨ mass w v ≤ n)

structure Pivots (z : A) (y : Y → A) (x : X → A) (a : A) (w : X → ℕ)
    (p : (X → ℕ) → Prop) (h d : ℕ) : Prop where
  fixed : a ∈ strip z y x h d (· = 0)
  pivot : ∀ v, ¬p v → ∃ m ≤ v, 0 < mass w m ∧
    a*powers x m ∈ strip z y x h d (fun u => mass w u < mass w m)

theorem oneReplacement (f : Pivots z y x a w p h d) {B n : ℕ} {v : X → ℕ}
    (hv : standard w p B (n+1) v) :
    a*powers x v ∈ strip z y x h d (standard w p B n) := by
  by_cases e : p v
  · have u := stripShift (q:=standard w p B n) f.fixed (v:=v) (u:=0) (le_refl 0)
      (fun _ => le_refl 0) (by
        rintro _ rfl
        rw [add_zero]
        exact ⟨hv.1,Or.inl e⟩)
    rw [mul_comm]
    simpa [show powers y 0 = 1 by simp [powers]] using u
  obtain ⟨m,le,_,lower⟩ := f.pivot v e
  have sub : v-m+m = v := funext fun i => Nat.sub_add_cancel (le i)
  have g : mass w (v-m)+mass w m = mass w v := by rw [← massAdd,sub]
  have u := stripShift (q:=standard w p B n) lower (v:=v-m) (u:=0) (le_refl 0)
    (fun _ => le_refl 0) (by
      intro r hr
      have := hv.2.resolve_left e
      have := hv.1
      unfold standard
      rw [massAdd]
      exact ⟨by omega,Or.inr (by omega)⟩)
  rw [← mul_assoc,mul_comm _ a,mul_assoc,pow_zero,one_mul,
    show powers y 0 = 1 by simp [powers],one_mul,← powersAdd,sub,
    zero_add,zero_add] at u
  exact u

theorem privateDivision (f : Pivots z y x a w p h d) (B n : ℕ)
    (g : b ∈ strip z y x H D (standard w p B n)) :
    a^n*b ∈ strip z y x (H+n*h) (D+n*d) (fun v => mass w v ≤ B ∧ p v) := by
  induction n generalizing H D b with
  | zero =>
    simp only [pow_zero,one_mul,zero_mul,add_zero]
    apply Submodule.span_mono _ g
    rintro u ⟨j,hj,t,ht,v,hv,rfl⟩
    refine ⟨j,hj,t,ht,v,⟨hv.1,?_⟩,rfl⟩
    by_contra e
    obtain ⟨m,le,pos,_⟩ := f.pivot v e
    have := hv.2.resolve_left e
    have eq : mass w m+mass w (v-m) = mass w v := by rw [← massAdd,add_comm,show v-m+m = v from funext fun i => Nat.sub_add_cancel (le i)]
    omega
  | succ n ih =>
    have step : a*b ∈ strip z y x (H+h) (D+d) (standard w p B n) := by
      apply stripMap g
      intro j hj u hu v hv
      rw [mul_left_comm a]
      exact stripScale (oneReplacement f hv) hj hu (fun _ h => h)
    rw [pow_succ,mul_assoc,Nat.succ_mul,Nat.succ_mul,add_comm (n*h),add_comm (n*d),
      ← add_assoc,← add_assoc]
    exact ih step
end ArticleI
