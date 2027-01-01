import ArticleOne.I4DescensoCost
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {d X B J Q : ℕ} {ρ δ m : ℝ}

theorem absorbNat (C X : ℕ) : C ≤ (X+2)^C :=
  (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem BasisSeed.entryBound (a : BasisSeed) :
    ∃ B : ℕ, ∀ t, Cost 1 B (a.entry t) := by
  have one (t : ZMod a.g) : ∃ z : ℤ, a.entry t = (z:ℚ) := by
    unfold entry
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,by simp⟩
  choose z hz using one
  exact ⟨univ.sup (fun t => (z t).natAbs),fun t => by
    rw [hz]; exact .int _ (le_sup (f := fun t => (z t).natAbs) (mem_univ t))⟩

namespace Data
variable (A : Data S I)
def WeightBound (p : ℕ) : Prop :=
  ∀ X : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (X+2)^p ∧
    ∀ i, ∀ s ∈ Plan.allowed S X, |A.c i s| ≤ (↑((X+2)^p):ℚ) ∧
      ∃ z : ℤ, (z:ℚ) = d*A.c i s

theorem clearWeights {p : ℕ} (h : A.WeightBound p) (X : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (X+2)^p ∧
      ∀ i, ∀ s ∈ Plan.allowed S X, Cost d ((X+2)^(p+p)) (A.c i s) := by
  obtain ⟨d,pos,le,read⟩ := h X
  refine ⟨d,pos,le,?_⟩
  intro i s mem
  obtain ⟨bd,z,eq⟩ := read i s mem
  refine ⟨z,eq,?_⟩
  have cap := mul_le_mul (Nat.cast_le (α := ℚ) |>.mpr le) bd (abs_nonneg _) (by positivity)
  rw [pow_add]
  have val : (↑z.natAbs:ℚ) = (d:ℚ)*|A.c i s| := by
    rw [Nat.cast_natAbs,Int.cast_abs,eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le (α := ℚ) |>.mp (by rw [val,Nat.cast_mul]; exact cap)

variable [Fintype I]

theorem seedBound : ∃ C : ℕ, ∀ X d B : ℕ, ∀ (i : I) (s n : ℕ), n ≤ X →
    Cost d B (A.c i s) →
    Cost d (B*(X+2)^C) (coeff n (inputSeed A.columns i s)) := by
  have localBound (i : I) : ∃ C : ℕ, ∀ X d B s n : ℕ, n ≤ X →
      Cost d B (A.c i s) →
      Cost d (B*(X+2)^C) (coeff n (inputSeed A.columns i s)) := by
    cases eq : A.kind i with
    | none =>
      refine ⟨0,?_⟩
      intro X d B s n hn cost
      simp [inputSeed,columns,eq,coeff_monomial]
      split
      · exact cost
      exact Cost.zero _ _
    | some a =>
      obtain ⟨C,cap⟩ := a.entryBound
      refine ⟨C+a.k,?_⟩
      intro X d B s n hn cost
      simp only [inputSeed,columns,eq,Option.elim_some,NeZero.ne a.g,ite_false,periodic,coeff_mk]
      split
      · split
        · rw [mul_zero]; exact .zero _ _
        · have w := (cost.mul ((cap ((n/s:ℕ):ZMod a.g)).weaken (absorbNat C X)))
          have v : Cost 1 ((X+2)^a.k) ((↑(n/s):ℚ)^a.k) := by
            simpa only [Int.cast_pow,Int.cast_natCast] using Cost.int (B := (X+2)^a.k) ((↑(n/s):ℤ)^a.k) (by
              simp only [Int.natAbs_pow,Int.natAbs_natCast]
              exact Nat.pow_le_pow_left ((Nat.div_le_self n s).trans (by omega)) _)
          rw [mul_comm (_:ℚ),pow_add,← mul_assoc]
          simpa using w.mul v
      exact .zero _ _
  choose C hC using localBound
  refine ⟨univ.sup C,?_⟩
  intro X d B i s n hn cost
  exact (hC i X d B s n hn cost).weaken (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_sup (f := C) (mem_univ i))))
end Data
end
end I4Descenso
