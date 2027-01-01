import Core.Depth191
noncomputable section
namespace II191
open Finset
variable {V : Type} [AddCommMonoid V] {q m M : ℕ}

structure Run (V : Type) [AddCommMonoid V] (q m M : ℕ) where
  letters : Finset ℕ
  lo : m ∈ letters
  hi : M ∈ letters
  bounds : ∀ d ∈ letters, m ≤ d ∧ d ≤ M
  pm : 0 < m
  pq : 0 < q
  S : ℕ → Finset ℕ
  valid : ∀ i n, n ∈ S i → 0 < n ∧ n.Coprime q
  term : ℕ → ℕ × ℕ → V
  bad : ℕ → ℕ → ℕ → Prop
  pivot : ∀ i n d, n ∈ S i → d ∈ letters → ¬ bad d i n → term i (n,d) ≠ 0
  next : ∀ i k, k ∈ S (i+1) ↔
    ∑ z ∈ ((S i ×ˢ letters).filter fun z => z.1*z.2 = k), term i z ≠ 0

namespace Run
variable (R : Run V q m M)
def low (i : ℕ) := if h : (R.S i).Nonempty then (R.S i).min' h else 0
def high (i : ℕ) := if h : (R.S i).Nonempty then (R.S i).max' h else 0
theorem ends (i : ℕ) (h : (R.S i).Nonempty) :
    R.low i ∈ R.S i ∧ R.high i ∈ R.S i ∧
    ∀ n ∈ R.S i, R.low i ≤ n ∧ n ≤ R.high i := by
  simp only [low,high,dite_eq_left h]
  exact ⟨min'_mem _ _,max'_mem _ _,fun n hn => ⟨min'_le _ _ hn,le_max' _ _ hn⟩⟩

theorem reach (i k : ℕ) (h : k ∈ R.S (i+1)) :
    ∃ n ∈ R.S i, ∃ d ∈ R.letters, n*d = k := by
  rw [R.next] at h
  obtain ⟨⟨n,d⟩,hz,_⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [mem_filter,mem_product] at hz
  exact ⟨n,hz.1.1,d,hz.1.2,hz.2⟩

theorem hits (i n d : ℕ) (hn : n ∈ R.S i) (hd : d ∈ R.letters)
    (uniq : ∀ a ∈ R.S i, ∀ b ∈ R.letters, a*b = n*d → a = n ∧ b = d)
    (ok : ¬ R.bad d i n) : n*d ∈ R.S (i+1) := by
  have mem : (n,d) ∈ ((R.S i ×ˢ R.letters).filter fun z => z.1*z.2 = n*d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hn,hd⟩,rfl⟩
  rw [R.next,sum_eq_single_of_mem (n,d) mem]
  · exact R.pivot i n d hn hd ok
  rintro ⟨a,b⟩ hz ne
  rw [mem_filter,mem_product] at hz
  exact (ne (Prod.ext (uniq a hz.1.1 b hz.1.2 hz.2).1 (uniq a hz.1.1 b hz.1.2 hz.2).2)).elim

theorem strict {a b n d : ℕ} (pn : 0 < n) (pd : 0 < d)
    (an : n ≤ a) (bd : d ≤ b) (eq : a*b = n*d) : a = n ∧ b = d := by
  have E : a = n := by
    apply le_antisymm _ an
    exact le_of_mul_le_mul_right ((Nat.mul_le_mul_left a bd).trans_eq eq) pd
  subst a
  exact ⟨rfl,mul_left_cancel₀ pn.ne' eq⟩

theorem left (i : ℕ) (h : (R.S i).Nonempty) (ok : ¬ R.bad m i (R.low i)) :
    (R.S (i+1)).Nonempty ∧ R.low (i+1) = R.low i*m := by
  obtain ⟨lo,_,b⟩ := R.ends i h
  have H := R.hits i _ _ lo R.lo (fun a ha d hd =>
    strict (R.valid i _ lo).1 R.pm (b a ha).1 (R.bounds d hd).1) ok
  have ne : (R.S (i+1)).Nonempty := ⟨_,H⟩
  obtain ⟨l,_,bb⟩ := R.ends _ ne
  obtain ⟨n,hn,d,hd,eq⟩ := R.reach _ _ l
  exact ⟨ne,le_antisymm (bb _ H).1 ((Nat.mul_le_mul (b n hn).1 (R.bounds d hd).1).trans_eq eq)⟩

theorem right (i : ℕ) (h : (R.S i).Nonempty) (ok : ¬ R.bad M i (R.high i)) :
    (R.S (i+1)).Nonempty ∧ R.high (i+1) = R.high i*M := by
  obtain ⟨_,hi,b⟩ := R.ends i h
  have H := R.hits i _ _ hi R.hi (by
    intro a ha d hd eq
    obtain ⟨e,f⟩ := strict (R.valid i _ ha).1 (R.pm.trans_le (R.bounds d hd).1)
      (b a ha).2 (R.bounds d hd).2 eq.symm
    exact ⟨e.symm,f.symm⟩) ok
  have ne : (R.S (i+1)).Nonempty := ⟨_,H⟩
  obtain ⟨_,r,bb⟩ := R.ends _ ne
  obtain ⟨n,hn,d,hd,eq⟩ := R.reach _ _ r
  exact ⟨ne,le_antisymm (eq.symm.trans_le (Nat.mul_le_mul (b n hn).2 (R.bounds d hd).2)) (bb _ H).2⟩
end Run
end II191
