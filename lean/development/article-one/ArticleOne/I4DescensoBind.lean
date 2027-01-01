import ArticleOne.I4DescensoOwner
namespace I4Descenso.Plan
open ArticleI Finset PowerSeries Real
open scoped Classical
noncomputable section
variable {N B D budget R : ℕ} {S : Alphabet} {Q u w cut : ℕ} {ρ C δ T : ℝ}

/-- The slot labelling retains separate positions even for equal heights. -/
structure Labelled {I : Type} (p : Plan N B D) (A : Finset I) (H : I → ℕ)
    (owner : ℕ → Option I) (S : Alphabet) (Q : ℕ) (δ T : ℝ) where
  tag : I → Fin N
  inside : ∀ j ∈ A, tag j ∈ p.boxes
  height : ∀ j ∈ A, p.H (tag j) = H j
  supported : ∀ k ∈ p.seeds, (p.f k).primeFactors ⊆ S
  spec : ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S →
    match owner r with
    | some j => j ∈ A ∧ r ∣ H j ∧ (H j:ℝ) ≤ T*r
    | none => (∀ j ∈ A, ¬r ∣ H j) ∧ (Q:ℝ)^(1-δ) < r

namespace Labelled
variable {I : Type} {p : Plan N B D} {A : Finset I} {H : I → ℕ} {owner : ℕ → Option I}
  (lab : Labelled p A H owner S Q δ T)

def pickBox (k : Fin N) (s : ℕ) :=
  if p.f k ≠ 0 ∧ 0 < s ∧ s.primeFactors ⊆ S ∧ k ∈ p.seeds then
    (owner (p.f k*s)).elim k lab.tag else k

include lab in
theorem smoothIndex {k s} (hk : k ∈ p.seeds) (hf : p.f k ≠ 0) (sp : 0 < s)
    (sm : s.primeFactors ⊆ S) : (p.f k*s).primeFactors ⊆ S := by
  rw [Nat.primeFactors_mul hf sp.ne']
  exact union_subset (lab.supported k hk) sm

def bind : Plan N B D := { p with
  owner := lab.pickBox
  whereAt := by
    intro k hk s
    unfold pickBox
    split
    · next h =>
      obtain ⟨hf,sp,sm,_⟩ := h
      have spec := lab.spec _ (Nat.mul_pos (Nat.pos_of_ne_zero hf) sp)
        (lab.smoothIndex hk hf sp sm)
      cases eq : owner (p.f k*s) with
      | none => exact Or.inl rfl
      | some j =>
        rw [eq] at spec
        exact Or.inr ⟨lab.inside j spec.1,hf,(lab.height j spec.1).symm ▸ spec.2.1⟩
    · exact Or.inl rfl

}
theorem ratios (k : Fin N) (hk : k ∈ p.seeds) (s : ℕ) (hs : s ∈ allowed S (u*Q+w))
    (hf : p.f k ≠ 0) :
    (lab.pickBox k s = k ∧ (Q:ℝ)^(1-δ) < ((p.f k:ℝ)*s)) ∨
    (lab.pickBox k s ≠ k ∧ (p.H (lab.pickBox k s):ℝ) ≤ T*(p.f k:ℝ)*s) := by
  obtain ⟨sp,sm⟩ := (mem_filter.mp hs).2
  have spec := lab.spec _ (Nat.mul_pos (Nat.pos_of_ne_zero hf) sp)
    (lab.smoothIndex hk hf sp sm)
  unfold pickBox
  simp only [hf,ne_eq,not_false_eq_true,sp,sm,hk,and_self,ite_true]
  cases eq : owner (p.f k*s) with
  | none =>
    rw [eq] at spec
    exact Or.inl ⟨rfl,by simpa using spec.2⟩
  | some j =>
    rw [eq] at spec
    have ne : lab.tag j ≠ k := fun e => p.notBox hk (e ▸ lab.inside j spec.1)
    exact Or.inr ⟨ne,by simpa [lab.height j spec.1,mul_assoc] using spec.2.2⟩

theorem geometry (cat : Catalogue S budget R)
    (pos : 0 < Q) (up : 0 < u) (base : Q.primeFactors ⊆ S)
    (center : (u:ℝ) ≤ C*(Q:ℝ)^ρ) (offset : (w:ℝ) ≤ C*(Q:ℝ)^ρ)
    (gap : w ≤ cut) (margin : (cut:ℝ) ≤ (Q:ℝ)^((1:ℝ)/2+ρ))
    (deg : ((∏ q ∈ S, q^(R+1))*(budget+1) : ℕ) ≤ C)
    (poles : ∑ k ∈ p.seeds, (p.order k+1) ≤ budget)
    (smooth : ∀ j ∈ p.boxes, (p.H j).primeFactors ⊆ S)
    (high : ∀ j ∈ p.boxes, w < p.H j)
    (small : ∀ j ∈ p.boxes, p.H j ^ 2 < Q → p.H j * (cat.P (p.H j)).natDegree ≤ cut)
    (root : ∀ s : ℕ, Q ≤ s^2 → w < s)
    (below : ∀ s : ℕ, s^2 < Q → s ≤ cut)
    (size : ∀ k ∈ p.seeds, T*(p.f k:ℝ) ≤ (Q:ℝ)^(2*ρ))
    (spare : ((Q:ℝ)^(2*ρ)*w)^2 < Q)
    (outside : ∀ k ∈ p.seeds, (p.f k:ℝ)*w ≤ (Q:ℝ)^(1-δ))
    (reserve : ∀ k ∈ p.seeds, (↑(u*Q+w):ℝ)*p.f k ≤ C*(Q:ℝ)^(2*ρ)*(Q:ℝ)^(1-δ)) :
    Geometry lab.bind cat Q u w cut ρ C := by
  refine ⟨pos,up,base,center,offset,gap,margin,deg,poles,smooth,high,small,root,below,?_,?_⟩
  · intro k hk s hs ne
    have hf := ((lab.bind.whereAt k hk s).resolve_left ne).2.1
    have le := ((lab.ratios k hk s hs hf).resolve_left (fun h => ne h.1)).2
    have bound := le.trans (mul_le_mul_of_nonneg_right (size k hk) (Nat.cast_nonneg s))
    refine ⟨bound,?_⟩
    intro large
    by_contra! h
    have smallH := bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))
    have less := (pow_le_pow_left₀ (by positivity) smallH 2).trans_lt spare
    exact (not_lt_of_ge large) (by exact_mod_cast less)
  · intro k hk s hs free hf
    have lt := ((lab.ratios k hk s hs hf).resolve_right (fun h => h.1 free)).2
    have fp : 0 < (p.f k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
    refine ⟨?_,?_⟩
    · exact_mod_cast lt_of_mul_lt_mul_left ((outside k hk).trans_lt lt) fp.le
    · have cp := (Nat.cast_nonneg _).trans deg
      apply le_of_mul_le_mul_right _ fp
      exact (reserve k hk).trans ((mul_le_mul_of_nonneg_left lt.le (by positivity)).trans_eq (by ring))
end Labelled
end
end I4Descenso.Plan
