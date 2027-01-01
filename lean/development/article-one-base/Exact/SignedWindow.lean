import Exact.WindowCount

/-! Reconstruction for one labelled top monomial after fibre deletion.
The isolation input supplies only a matching. The inverse direction uses
the actual degree and small-position caps. -/
noncomputable section
namespace WindowCheck
open Finset MvPolynomial

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {S M E R A : Type} [Fintype S] [Fintype M] [Fintype E] [Fintype R] [Fintype A]
variable {K : Type} [Field K]

def assignedDegree (x : S → ℕ) (d : M → ℕ) (q : S → E → ℕ)
    (a : ArrayData S M E) := (∑ i, d (a.1 i)) + ∑ j, q j (a.2 j) = ∑ j, x j

omit [Fintype M] [Fintype E] in
theorem degreeOfSlots (x : S → ℕ) (d : M → ℕ) (q : S → E → ℕ)
    (ok : S → S → M → E → Prop)
    (block : ∀ j i m e, ok j i m e → d m+q j e = x j)
    {a : ArrayData S M E} {σ : Equiv.Perm S} (good : assigned ok σ a) :
    assignedDegree x d q a := by
  unfold assignedDegree
  rw [← Equiv.sum_comp σ (fun i => d (a.1 i)),← sum_add_distrib]
  exact sum_congr rfl fun j _ => block _ _ _ _ (good j)

def retained {l : ℕ} (x : S → ℕ) (d : M → ℕ) (q : S → E → ℕ)
    (H cap : A → ℕ) (res : R → A → ℕ) (ray : R → ℕ)
    (near : S → E → Prop) (h : ℤ) (r : R) (a : ArrayData S M E) (b : A → Fin (l+1)) :=
  ((∑ j, x j : ℕ) : ℤ) + h =
    (((∑ i, d (a.1 i)) + (∑ j, q j (a.2 j)) + ray r + ∑ i, H i*(b i).val : ℕ) : ℤ) ∧
  (∀ j, near j (a.2 j)) ∧ ∀ i, res r i + H i*(b i).val ≤ cap i

theorem signedWindow {l w : ℕ} (x : S → ℕ) (d : M → ℕ) (q : S → E → ℕ)
    (H cap : A → ℕ) (res : R → A → ℕ) (ray : R → ℕ)
    (near : S → E → Prop) (h : ℤ) (wh : h ≤ w)
    (high : ∀ i, w < H i) (room : ∀ i, H i ≤ cap i) (sub : ∀ r i, res r i ≤ ray r)
    (ok : S → S → M → E → Prop)
    (block : ∀ j i m e, ok j i m e → d m+q j e = x j)
    (fits : ∀ j i m e, ok j i m e → near j e)
    (sep : ∀ j k i m e f, ok j i m e → ok k i m f → j = k)
    (u : S → M → K) (v : S → E → K) (c : S → K) (nz : ∀ j, c j ≠ 0)
    (rayWeight : R → K) (small : A → Fin (l+1) → K)
    (isolate : ∀ r a b, retained x d q H cap res ray near h r a b →
      rayWeight r * rawWeight u v a * (∏ i, small i (b i)) ≠ 0 →
        ∃ σ, assigned ok σ a) :
    (∑ r, ∑ a, ∑ b : A → Fin (l+1),
      if retained x d q H cap res ray near h r a b then
        rayWeight r * rawWeight u v a * ∏ i, small i (b i) else 0) =
      ((∏ i, small i 0)*(∏ j, c j)) *
        (∑ r, if (ray r : ℤ) = h then rayWeight r else 0) *
          mvCoeff (target S) (∏ i, ∑ j, C (slotEntry ok u v c i j) * X j) := by
  let keep (a : ArrayData S M E) := ∃ σ, assigned ok σ a
  have count := signedCount ok u v c nz sep keep (fun _ _ h => h) (fun σ _ _ e => ⟨σ,e⟩)
  let Z := ∏ i, small i 0
  have inner (r : R) (a : ArrayData S M E) :
      (∑ b : A → Fin (l+1), if retained x d q H cap res ray near h r a b then
        rayWeight r * rawWeight u v a * ∏ i, small i (b i) else 0) =
      (if (ray r : ℤ) = h then rayWeight r else 0) * (if keep a then rawWeight u v a else 0) * Z := by
    have read (b : A → Fin (l+1)) (hb : retained x d q H cap res ray near h r a b)
        (n : rayWeight r * rawWeight u v a * (∏ i, small i (b i)) ≠ 0) :
        (ray r : ℤ) = h ∧ keep a ∧ b = 0 := by
      obtain ⟨σ,g⟩ := isolate r a b hb n
      have degree := degreeOfSlots x d q ok block g
      have eq := hb.1
      unfold assignedDegree at degree
      rw [degree] at eq
      obtain ⟨_,off,t⟩ := residual H (fun i => (b i).val) w (ray r) h high wh (by omega)
      exact ⟨t.symm,⟨σ,g⟩,funext fun i => Fin.ext (off i)⟩
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · by_cases g : (ray r : ℤ) = h ∧ keep a
      · obtain ⟨hh,ha⟩ := g
        rw [if_pos hh,if_pos ha]
        obtain ⟨σ,good⟩ := ha
        have degree := degreeOfSlots x d q ok block good
        unfold assignedDegree at degree
        have m : retained x d q H cap res ray near h r a (0 : A → Fin (l+1)) := by
          refine ⟨?_,fun j => fits _ _ _ _ (good j),fun i => ?_⟩
          · simp only [degree,Pi.zero_apply,Fin.val_zero,mul_zero,sum_const_zero,add_zero]
            omega
          simp only [Pi.zero_apply,Fin.val_zero,mul_zero,add_zero]
          exact (sub r i).trans ((show ray r ≤ w by omega).trans ((high i).le.trans (room i)))
        rw [if_pos m]
        rfl
      have z : (if (ray r : ℤ) = h then rayWeight r else 0) *
          (if keep a then rawWeight u v a else 0) * Z = 0 := by
        by_cases e : (ray r : ℤ) = h
        · rw [if_neg (fun m => g ⟨e,m⟩),mul_zero,zero_mul]
        rw [if_neg e,zero_mul,zero_mul]
      rw [z]
      split
      next hb =>
        by_contra v
        have t := read 0 hb v
        exact g ⟨t.1,t.2.1⟩
      rfl
    intro b _ nb
    split
    next hb =>
      by_contra v
      exact nb (read b hb v).2.2
    rfl
  simp_rw [inner,← sum_mul,← mul_sum]
  rw [← sum_mul]
  have bridge : (∑ a, if keep a then rawWeight u v a else 0) =
      (∏ j, c j) * mvCoeff (target S) (∏ i, ∑ j, C (slotEntry ok u v c i j) * X j) := by
    refine Eq.trans ?_ count
    apply sum_congr rfl
    intro a _
    by_cases h : keep a <;> simp only [h,if_true,if_false]
  rw [bridge]
  unfold Z
  ring
end WindowCheck
