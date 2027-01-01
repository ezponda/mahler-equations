import ArticleOne.I4DescensoGrouped
namespace I4Descenso
open Finset PowerSeries
noncomputable section
variable {N B D : ℕ}

structure Local (S : Finset ℕ) (L : Layout N B D) (F : Factors N)
    (Q u w cut : ℕ) (ρ C : ℝ) : Prop where
  pos : 0 < Q
  up : 0 < u
  base : Q.primeFactors ⊆ S
  smooth : ∀ k ∈ L.P ∪ L.M, (F.r k).primeFactors ⊆ S
  center : (u:ℝ) ≤ C*(Q:ℝ)^ρ
  offset : (w:ℝ) ≤ C*(Q:ℝ)^ρ
  gap : w ≤ cut
  margin : (cut:ℝ) ≤ (Q:ℝ)^((1:ℝ)/2+ρ)
  large : ∀ k ∈ L.P, w < F.r k
  small : ∀ k ∈ L.M, F.limit (F.group k) ≤ cut
  boxes : ∀ k ∈ L.boxes, ∀ j, coeff j (F.f k) ≠ 0 → (j:ℝ) ≤ C * F.r k
  seed : ∀ k ∈ (L.P ∪ L.M) \ L.boxes,
    (↑(min (F.limit (F.group k)) (u*Q+w)):ℝ) ≤ C*(Q:ℝ)^(2*ρ)*F.r k ∨
    (∀ j, coeff j (F.f k) ≠ 0 → j = F.r k)
  cp : Layout.cleared F L.P (u*Q+w)
  cm : Layout.cleared F L.M (u*Q+w)

namespace Layout
variable {S : Finset ℕ} {L : Layout N B D} {F : Factors N}
    {Q u w cut n : ℕ} {ρ C : ℝ} (loc : Local S L F Q u w cut ρ C)
include loc

theorem support (a : Fin N → ℕ) (k : Fin N) (hk : k ∈ insert L.d (L.terms a (u*Q) n)) :
    (L.scale F Q k).primeFactors ⊆ S := by
  rcases L.activeCases _ _ _ _ hk with rfl|⟨rfl,_⟩|⟨mem,_⟩
  · simpa [scale] using loc.base
  · simp [scale,L.dh.symm]
  simpa [scale,ne_of_mem_of_not_mem mem L.fresh,ne_of_mem_of_not_mem mem L.off] using loc.smooth k mem

theorem caps (hp : 0 < ρ) (hc : 1 ≤ C) (lo : u*Q-w ≤ n) (hi : n ≤ u*Q+w)
    (a : Fin N → ℕ) (data : ∀ k ∈ L.P ∪ L.M,
      coeff (a k) (F.f k) ≠ 0 ∧ a k ≤ F.limit (F.group k) ∧ a k ≤ u*Q+w)
    (k : Fin N) (hk : k ∈ insert L.d (L.terms a (u*Q) n)) :
    (L.mult F a (u*Q) n u k : ℝ) ≤
      C*(Q:ℝ)^(if L.kind k = 0 then 0 else if L.kind k = 1 then 2*ρ else ρ) := by
  rcases L.activeCases _ _ _ _ hk with rfl|⟨rfl,_⟩|⟨mem,ne⟩
  · simpa [mult,kind] using loc.center
  · have h : ((↑(u*Q):ℤ)-n).natAbs ≤ w := by omega
    simpa [mult,kind,L.dh.symm] using (Nat.cast_le.mpr h).trans loc.offset
  obtain ⟨eq,_,pr⟩ := L.factors F a Q u n loc.pos loc.up (fun j hj => (data j hj).1) k hk
  rw [L.read a _ _ mem,Int.natAbs_natCast] at eq
  have dk := ne_of_mem_of_not_mem mem L.fresh
  have ok := ne_of_mem_of_not_mem mem L.off
  simp only [scale,dk,ok,ite_false] at eq pr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < F.r k by exact_mod_cast pr)
  rw [← Nat.cast_mul,← eq]
  by_cases box : k ∈ L.boxes
  · simpa [kind,dk,ok,box] using loc.boxes k box _ (data k mem).1
  have h : (a k:ℝ) ≤ C*(Q:ℝ)^(2*ρ)*F.r k := by
    rcases loc.seed k (mem_sdiff.mpr ⟨mem,box⟩) with h|h
    · exact (Nat.cast_le.mpr (le_min (data k mem).2.1 (data k mem).2.2)).trans h
    · rw [h _ (data k mem).1]
      exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc
        (Real.one_le_rpow (by exact_mod_cast loc.pos) (by positivity)))
  simpa [kind,dk,ok,box] using h

theorem sides (lo : u*Q-w ≤ n) (hi : n ≤ u*Q+w) (a : Fin N → ℕ)
    (data : ∀ k ∈ L.P ∪ L.M, coeff (a k) (F.f k) ≠ 0 ∧ a k ≤ F.limit (F.group k) ∧ a k ≤ u*Q+w) :
    (∀ k ∈ L.P.filter (fun k => a k ≠ 0), (w:ℤ) < L.signed a (u*Q) n k) ∧
    ∀ k ∈ L.terms a (u*Q) n, k ∉ L.P.filter (fun k => a k ≠ 0) →
      |L.signed a (u*Q) n k| ≤ cut := by
  constructor
  · intro k hk
    obtain ⟨h,ne⟩ := mem_filter.mp hk
    have mem : k ∈ L.P ∪ L.M := mem_union_left _ h
    rw [L.read a _ _ mem]
    exact_mod_cast (loc.large k h).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
      (F.divides k _ (data k mem).1))
  intro k hk neg
  have gap := loc.gap
  rcases L.activeCases _ _ _ _ (mem_insert_of_mem hk) with rfl|⟨rfl,_⟩|⟨mem,ne⟩
  · unfold terms active at hk
    split at hk <;> simp [L.dh,L.fresh] at hk
  · simp only [signed,L.dh.symm,ite_false,ite_true,abs_le]
    omega
  · have hm := (mem_union.mp mem).resolve_left (fun h => neg (mem_filter.mpr ⟨h,ne⟩))
    rw [L.read a _ _ mem,abs_of_nonneg (by positivity)]
    exact_mod_cast (data k mem).2.1.trans (loc.small k hm)
end Layout
end
end I4Descenso
