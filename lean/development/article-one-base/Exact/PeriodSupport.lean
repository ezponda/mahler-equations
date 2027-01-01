import Exact.PeriodDegree

/-! Allowed primitive positions for the degree and support estimates.
The value m = 0 excludes all exceptional positive dilations. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {t k h m n s d p : ℕ} {u : Series} {g : Rot p}

def fitsPeriod (t k h s : ℕ) : Option Label → Prop
  | none => t*(k+1)+s ≤ h
  | some a => a.weight ≤ k ∧ s*a.level ∣ t

def periodTerms (t k h m : ℕ) := seedSpan fun s a => fitsPeriod t k h s a ∨ m ∣ s

theorem periodMem (mem : u ∈ periodTerms t k h m) : u ∈ seedSpace := by
  apply Submodule.span_mono _ mem
  rintro _ ⟨s,a,b,_,rfl⟩
  exact ⟨s,a,b,rfl⟩

theorem fitsDegree {a : Option Label} (hs : 0 < s) (h0 : t*(k+1) ≤ h)
    (b : fitsPeriod t k h s a) :
    shortZ h (periodFactor t k * V s (basisSeed a)) := by
  cases a with
  | none =>
    rw [basisSeed,seedSequence,impulseSeed,Vexpand hs.ne',expand_X]
    apply finiteShort
    intro i hi
    have mono : shortZ s (X^s) := ⟨Polynomial.X^s,by simp,by simp⟩
    exact shortVanish (shortMul (periodShort le_rfl) mono) (lt_of_le_of_lt b hi)
  | some a =>
    exact finiteShort fun _ hi => shortVanish (denseDegree a b.1 hs b.2) (h0.trans_lt hi)

theorem sparsePeriod (h0 : t*(k+1) ≤ h) (dv : m ∣ t ∨ m = 0)
    (mem : u ∈ periodTerms t k h m) (hi : h < n) (nd : ¬m ∣ n) :
    coeff n (periodFactor t k * u) = 0 := by
  induction mem using Submodule.span_induction with
  | mem f h =>
    obtain ⟨s,hs,a,b,rfl⟩ := h
    rcases b with b|b
    · exact shortVanish (fitsDegree hs h0 b) hi
    have pos := Nat.pos_of_dvd_of_pos b hs
    have mt := dv.resolve_right pos.ne'
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨i,j⟩ v
    have e : i+j = n := mem_antidiagonal.mp v
    change coeff i (periodFactor t k) * coeff j (V s (basisSeed a)) = 0
    by_cases z : coeff i (periodFactor t k) = 0
    · rw [z,zero_mul]
    have no : ¬s ∣ j := fun r => nd (e ▸ dvd_add (periodLattice mt pos z) (b.trans r))
    rw [V,coeff_mk,if_neg no,mul_zero]
  | zero => simp
  | add x y _ _ a b => rw [mul_add,map_add,a,b,add_zero]
  | smul a x _ e => rw [mul_smul_comm,map_smul,e,smul_zero]

theorem periodClear (prim : IsPrimitiveRoot (rootVal p g) d) (ht : 0 < t)
    (dv : d ∣ t) (h0 : t*(k+1) ≤ h) {I : Type} {x : I → Series}
    (mem : ∀ i, x i ∈ periodTerms t k h 0) : clearsAt g x h (periodFactor t k) := by
  refine ⟨?_,periodShort h0,?_⟩
  · intro e
    have := congrArg constantCoeff e
    simp [periodFactor,zero_pow ht.ne'] at this
  intro i
  apply finiteShort
  intro n hi
  rw [periodCoeff prim dv,sparsePeriod h0 (Or.inr rfl) (mem i) hi
    (by simp;omega),mul_zero]

theorem periodRow (hp : p.Prime) (prim : IsPrimitiveRoot (rootVal p g) (p^n))
    (ht : 0 < t) (dv : p^n ∣ t) (mt : m ∣ t) (h0 : t*(k+1) ≤ h)
    {I : Type} [Fintype I] {x : I → Series} {H : ℕ} (hm : H < m)
    (mem : ∀ i, x i ∈ periodTerms t k h m)
    (edge : ∀ c : I → K, (∃ i, c i ≠ 0) → largeLabel (p^n) (h+H) (∑ i, c i • x i)) :
    rowTestZ H (fun i => increment (x i) g) := by
  apply rowFromLattice (periodFactor t k) (periodShort h0) hm
  · intro i l hl nz
    by_contra v
    apply nz
    rw [periodCoeff prim dv,sparsePeriod h0 (Or.inl mt) (mem i) hl v,mul_zero]
  have le : t ≤ t*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact constantTail hp prim ht dv (by omega) (fun i => periodMem (mem i)) edge
end ArticleI
