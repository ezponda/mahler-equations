import ArticleOne.I4DescensoLabels
namespace I4Descenso
open Finset PowerSeries
noncomputable section

/-- Each slot has a dilation r. A box contributes W(z^r), a seed
contributes a series in z^r. The group label denotes its clearing box. -/
structure Factors (N : ℕ) where
  f : Fin N → PS
  r : Fin N → ℕ
  group : Fin N → Fin N
  limit : Fin N → ℕ
  divides : ∀ k j, coeff j (f k) ≠ 0 → r k ∣ j

variable {N B D : ℕ}
namespace Layout
variable (L : Layout N B D)

def side (F : Factors N) (s : Slots N) := ∏ k ∈ s, F.f k

def cleared (F : Factors N) (s : Slots N) (U : ℕ) : Prop :=
  ∀ j d, d ≤ U → coeff d (side F (s.filter fun k => F.group k = j)) ≠ 0 → d ≤ F.limit j

theorem pair (F : Factors N) {i n U : ℕ} (hi : i ≤ n) (hu : n ≤ U)
    (cp : cleared F L.P U) (cm : cleared F L.M U)
    (p : coeff i (side F L.P) ≠ 0) (m : coeff (n-i) (side F L.M) ≠ 0) :
    ∃ a : Fin N → ℕ, ∑ k ∈ L.P, a k = i ∧ ∑ k ∈ L.M, a k = n-i ∧
      ∀ k ∈ L.P ∪ L.M, coeff (a k) (F.f k) ≠ 0 ∧ a k ≤ F.limit (F.group k) ∧ a k ≤ U := by
  obtain ⟨b,hb,nb⟩ := grouped L.P F.f F.group F.limit i
    (fun j d hd => cp j d (hd.trans (hi.trans hu))) p
  obtain ⟨c,hc,nc⟩ := grouped L.M F.f F.group F.limit (n-i)
    (fun j d hd => cm j d (by omega)) m
  have dis (k) (hk : k ∈ L.M) : k ∉ L.P := fun h => disjoint_left.mp L.dis h hk
  refine ⟨fun k => if k ∈ L.P then b k else c k,?_,?_,?_⟩
  · exact (sum_congr rfl fun k hk => by simp [hk]).trans hb
  · exact (sum_congr rfl fun k hk => by simp [dis k hk]).trans hc
  intro k hk
  rcases mem_union.mp hk with h|h
  · simp only [h,ite_true]
    exact ⟨(nb k h).1,(nb k h).2.1,(nb k h).2.2.trans (hi.trans hu)⟩
  · simp only [dis k h,ite_false]
    exact ⟨(nc k h).1,(nc k h).2.1,(nc k h).2.2.trans (by omega)⟩

def scale (F : Factors N) (Q : ℕ) (k : Fin N) :=
  if k = L.d then Q else if k = L.h then 1 else F.r k

def mult (F : Factors N) (a : Fin N → ℕ) (x n u : ℕ) (k : Fin N) :=
  if k = L.d then u else if k = L.h then ((x:ℤ)-n).natAbs else a k / F.r k

theorem activeCases (a : Fin N → ℕ) (x n : ℕ) (k : Fin N)
    (hk : k ∈ insert L.d (L.terms a x n)) :
    k = L.d ∨ (k = L.h ∧ x ≠ n) ∨ (k ∈ L.P ∪ L.M ∧ a k ≠ 0) := by
  unfold terms active at hk
  split at hk <;> simp only [mem_insert,mem_filter] at hk <;> tauto

theorem factors (F : Factors N) (a : Fin N → ℕ) (Q u n : ℕ)
    (pos : 0 < Q) (up : 0 < u)
    (nz : ∀ k ∈ L.P ∪ L.M, coeff (a k) (F.f k) ≠ 0)
    (k : Fin N) (hk : k ∈ insert L.d (L.terms a (u*Q) n)) :
    (L.signed a (u*Q) n k).natAbs = L.mult F a (u*Q) n u k * L.scale F Q k ∧
      0 < L.mult F a (u*Q) n u k ∧ 0 < L.scale F Q k := by
  rcases L.activeCases _ _ _ _ hk with rfl|⟨rfl,ne⟩|⟨mem,ne⟩
  · simp [signed,mult,scale,pos,up,Int.natAbs_mul]
  · simp [signed,mult,scale,L.dh.symm,Int.natAbs_pos,sub_ne_zero]; exact_mod_cast ne
  have dvd := F.divides k _ (nz k mem)
  have e := Nat.div_mul_cancel dvd
  have positive : 0 < a k / F.r k * F.r k := e.symm ▸ Nat.pos_of_ne_zero ne
  simp only [L.read a _ _ mem,Int.natAbs_natCast,mult,scale,
    ne_of_mem_of_not_mem mem L.fresh,ne_of_mem_of_not_mem mem L.off,ite_false]
  exact ⟨e.symm,Nat.pos_of_mul_pos_right positive,Nat.pos_of_mul_pos_left positive⟩
end Layout
end
end I4Descenso
