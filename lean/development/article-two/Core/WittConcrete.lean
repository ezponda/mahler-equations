import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Monad
noncomputable section
namespace II107
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {I : Type} {n : I → ℕ}
abbrev W (p : ℕ) (k : Type) (n : I → ℕ) := ∀ j, TruncatedWittVector p (n j) k
def coord (x : W p k n) (a : Σ j, Fin (n j)) := TruncatedWittVector.coeff a.2 (x a.1)
def first (pos : ∀ j, 0 < n j) (x : W p k n) (j : I) := coord x ⟨j,0,pos j⟩
def layer (i : ℕ) (b : I → k) : W p k n := fun j =>
  TruncatedWittVector.mk p fun a => if a.val = i then b j ^ (p^i) else 0
def van (i : ℕ) (x : W p k n) := ∀ j (a : Fin (n j)), a.val < i → coord x ⟨j,a⟩ = 0

theorem vanishSub (i : ℕ) (x y : W p k n)
    (h : ∀ j (a : Fin (n j)), a.val < i → coord x ⟨j,a⟩ = coord y ⟨j,a⟩) :
    van i (x-y) := by
  intro j a ha
  let T := TruncatedWittVector.truncate (p := p) (R := k) (min_le_right i (n j))
  have eq : T (x j) = T (y j) := by
    apply TruncatedWittVector.ext
    intro b
    simp only [T,TruncatedWittVector.coeff_truncate]
    exact h j _ (lt_min_iff.mp b.isLt).1
  let b : Fin (min i (n j)) := ⟨a.val,lt_min ha a.isLt⟩
  have e := congrArg (TruncatedWittVector.coeff b) (show T (x j - y j) = 0 by rw [map_sub,eq,sub_self])
  simp only [T,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero] at e
  exact e

theorem shift (pos : ∀ j, 0 < n j) (i : ℕ) (x : W p k n) :
    van (i+1) (layer i (first pos x) - (p^i : ℕ) • x) := by
  apply vanishSub
  intro j a ha
  obtain ⟨u,hu⟩ := WittVector.truncate_surjective p (n j) k (x j)
  change TruncatedWittVector.coeff a (TruncatedWittVector.mk p _) =
    TruncatedWittVector.coeff a ((p^i : ℕ) • x j)
  rw [TruncatedWittVector.coeff_mk,← hu,nsmul_eq_mul,Nat.cast_pow,mul_comm,
    ← map_natCast (WittVector.truncate (n j)) p,← map_pow,← map_mul,WittVector.coeff_truncate]
  split
  · next he =>
      have e : first pos x j = u.coeff 0 := by
        unfold first coord
        rw [← hu,WittVector.coeff_truncate]
      rw [e,he]
      simpa using (WittVector.mul_pow_charP_coeff_succ u (m := 0) (n := i)).symm
  · exact (WittVector.mul_pow_charP_coeff_zero u (by omega : a.val < i)).symm

theorem wittSubgroup (pos : ∀ j, 0 < n j) (N : ℕ) (bound : ∀ j, n j ≤ N)
    (H : AddSubgroup (W p k n))
    (closed : ∀ x, (∀ P : MvPolynomial (Σ j, Fin (n j)) k,
      (∀ y ∈ H, aeval (coord y) P = 0) → aeval (coord x) P = 0) → x ∈ H)
    (dense : ∀ P : MvPolynomial I k, (∀ y ∈ H, aeval (first pos y) P = 0) →
      ∀ b : I → k, aeval b P = 0) : H = ⊤ := by
  have aux : ∀ i ≤ N, ∀ x, van i x → x ∈ H := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro x hx
      have e : x = 0 := by
        funext j
        apply TruncatedWittVector.ext
        intro a
        rw [Pi.zero_apply,TruncatedWittVector.coeff_zero]
        exact hx j a (lt_of_lt_of_le a.isLt (bound j))
      rw [e]; exact H.zero_mem
    | of_succ i hi ih =>
      have step (x : W p k n) (hx : x ∈ H) : layer i (first pos x) ∈ H := by
        simpa using H.add_mem (ih _ (shift pos i x)) (H.nsmul_mem hx (p^i))
      have all (b : I → k) : (layer i b : W p k n) ∈ H := by
        apply closed
        intro P hp
        let pol : (Σ j, Fin (n j)) → MvPolynomial I k := fun a =>
          if a.2.val = i then X a.1 ^ (p^i) else 0
        have e (c : I → k) : aeval c (bind₁ pol P) = aeval (coord (layer i c : W p k n)) P := by
          rw [aeval_bind₁]
          congr 2
          funext a
          by_cases h : a.2.val = i <;> simp [pol,coord,layer,h]
        rw [← e]
        exact dense _ (fun y hy => by rw [e]; exact hp _ (step y hy)) b
      intro x hx
      let v : I → k := fun j => if h : i < n j then coord x ⟨j,i,h⟩ else 0
      choose b hb using fun j => IsAlgClosed.exists_pow_nat_eq (v j) (show 0 < p^i from pow_pos (Fact.out : p.Prime).pos _)
      have hd : van (i+1) (x - layer i b) := by
        apply vanishSub
        intro j a ha
        change coord x ⟨j,a⟩ = TruncatedWittVector.coeff a (TruncatedWittVector.mk p _)
        rw [TruncatedWittVector.coeff_mk]
        split
        · next he =>
            rw [hb]
            subst i
            simp [v,a.isLt]
        · exact hx j a (by omega)
      simpa using H.add_mem (ih _ hd) (all b)
  exact top_unique fun x _ => aux 0 (Nat.zero_le _) x (fun _ _ h => by omega)
