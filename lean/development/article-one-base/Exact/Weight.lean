import Exact.Prefix

/-! A logarithmic cost for expressions over a fixed finite set of algebraic
constants. Sums pay for the logarithm of their length once. -/
noncomputable section
namespace ArticleI
open scoped Classical
abbrev Constants := Finset K

inductive Weight (s : Constants) : ℕ → K → Prop where
  | zero (n : ℕ) : Weight s n 0
  | one : Weight s 0 1
  | atom (x) : x ∈ s → Weight s 1 x
  | neg {n x} : Weight s n x → Weight s n (-x)
  | mul {n m x y} : Weight s n x → Weight s m y → Weight s (n+m) (x*y)
  | sum {ι : Type} (t : Finset ι) (f : ι → K) {n m} : t.card ≤ 2^m →
      (∀ i ∈ t, Weight s n (f i)) → Weight s (n+m) (∑ i ∈ t, f i)
  | raise {n m x} : Weight s n x → n ≤ m → Weight s m x

variable {s u : Constants} {n m : ℕ} {x y : K}

theorem weightExtend (sub : s ⊆ u) (h : Weight s n x) : Weight u n x := by
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | atom _ h => exact .atom _ (sub h)
  | neg _ ih => exact .neg ih
  | mul _ _ i j => exact .mul i j
  | sum t f h _ ih => exact .sum t f h ih
  | raise _ h ih => exact .raise ih h

theorem weightAdd (a : Weight s n x) (b : Weight s n y) : Weight s (n+1) (x+y) := by
  let f (z : Bool) := if z then y else x
  have h : Weight s (n+1) (∑ z, f z) := Weight.sum Finset.univ f (by decide : _ ≤ 2^1)
    (fun z _ => by cases z; exact a; exact b)
  simpa [f,Fintype.sum_bool,add_comm] using h

theorem weightNat (h : n ≤ 2^m) : Weight s m n := by
  simpa using Weight.sum (s:=s) (Finset.range n) (fun _ => 1)
    (by simpa using h : (Finset.range n).card ≤ 2^m) (fun _ _ => Weight.one)

theorem weightPow (a : Weight s n x) (k : ℕ) : Weight s (n*k) (x^k) := by
  induction k with
  | zero => simpa using (Weight.one (s:=s))
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact .mul ih a

def LogGrowth (f : Series) :=
  ∃ (s : Constants) (k : ℕ), ∀ t n : ℕ, n < 2^t →
    Weight s (k*t) (PowerSeries.coeff n f)

theorem growthSeed (a : Option Label) : LogGrowth (seed (seedSequence a)) := by
  cases a with
  | none =>
    refine ⟨∅,1,fun t n _ => ?_⟩
    rw [seed,PowerSeries.coeff_mk]
    by_cases h : n = 1
    · simpa [seedSequence,impulse,h] using
        (Weight.raise (s:=∅) Weight.one (Nat.zero_le t))
    simp [seedSequence,impulse,h,Weight.zero]
  | some a =>
    let : NeZero a.level := ⟨a.positive.ne'⟩
    refine ⟨Finset.univ.image a.χ,a.weight+1,fun t n hn => ?_⟩
    rw [seed,PowerSeries.coeff_mk]
    split
    · exact .zero _
    next ne =>
      have ht : 0 < t := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at hn; omega)
      rw [seedSequence,labelValue]
      apply Weight.raise (Weight.mul (weightPow (weightNat hn.le) a.weight)
        (Weight.atom _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      rw [Nat.add_mul,one_mul,mul_comm t]
      omega

theorem growthDilation (d : ℕ) {f : Series} (h : LogGrowth f) : LogGrowth (V d f) := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨s,k,fun t n hn => ?_⟩
  rw [V,PowerSeries.coeff_mk]
  split
  · exact h t _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn)
  · exact .zero _

theorem growthRHS {R : Series} (hr : AllowedRHS R) : LogGrowth R := by
  have h := rationalSeedSpace hr
  clear hr
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,_,a,rfl⟩ := h
    exact growthDilation d (growthSeed a)
  | zero => exact ⟨∅,0,fun _ _ _ => by rw [map_zero]; exact .zero _⟩
  | add f g hf hg a b =>
    obtain ⟨s,k,a⟩ := a
    obtain ⟨u,l,b⟩ := b
    refine ⟨s ∪ u,k+l+1,fun t n hn => ?_⟩
    rw [map_add]
    by_cases ht : t = 0
    · rw [ht,pow_zero] at hn
      rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,(seedSpaceAllowed hf).1,
        (seedSpaceAllowed hg).1,add_zero]
      exact .zero _
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact .raise (weightAdd (Weight.raise (weightExtend Finset.subset_union_left (a t n hn))
      (Nat.le_add_right _ (l*t))) (Weight.raise (weightExtend Finset.subset_union_right (b t n hn))
      (Nat.le_add_left _ _))) (by omega)
  | smul c f hf a =>
    obtain ⟨s,k,a⟩ := a
    refine ⟨insert c s,k+1,fun t n hn => ?_⟩
    rw [PowerSeries.coeff_smul,smul_eq_mul]
    by_cases ht : t = 0
    · rw [ht,pow_zero] at hn
      rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (seedSpaceAllowed hf).1,mul_zero]
      exact .zero _
    rw [Nat.add_mul,one_mul]
    exact .raise (.mul (.atom _ (Finset.mem_insert_self _ _))
      (weightExtend (Finset.subset_insert _ _) (a t n hn))) (by omega)
end ArticleI
