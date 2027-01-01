import ArticleOne.I4DescensoFibKinds

namespace I4Descenso.Fib
open ArticleI Finset Mesh
open scoped Classical
noncomputable section

/-- The submonoid support used for the Fibonacci weights gives the smooth
positive indices used by the filter construction. -/
theorem monoSmooth {S : Finset ℕ} (hs : PrimeSet S) {n : ℕ} (h : n ∈ mono S) :
    0 < n ∧ n.primeFactors ⊆ S := by
  apply Submonoid.closure_induction (motive := fun n _ => 0 < n ∧ n.primeFactors ⊆ S) _ _ _ h
  · intro p hp
    have pr := hs p hp
    exact ⟨pr.pos,by rw [pr.primeFactors]; exact singleton_subset_iff.mpr hp⟩
  · simp
  · intro a b _ _ ha hb
    refine ⟨Nat.mul_pos ha.1 hb.1,?_⟩
    rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne']
    exact union_subset ha.2 hb.2

private theorem scaleWeightsBound {S : Finset ℕ} (A : Data S Bool)
    (u : Bool → ℕ → ℤ) (c : Bool → ℚ)
    (read : ∀ i n, A.c i n = (u i n : ℚ)*c i)
    (bound : ∀ i n, |u i n| ≤ 1) :
    ∃ p, A.WeightBound p := by
  obtain ⟨d,B,pos,clear⟩ := finiteCost (univ.image c)
  let p := max d B
  refine ⟨p,?_⟩
  intro X
  have dcap : d ≤ (X+2)^p := (le_max_left _ _).trans (absorbNat p X)
  have Bcap : B ≤ (X+2)^p := (le_max_right _ _).trans (absorbNat p X)
  refine ⟨d,pos,dcap,?_⟩
  intro i n _
  have cu : (u i n).natAbs ≤ 1 := by
    have intBound : ((u i n).natAbs:ℤ) ≤ 1 := by
      simpa only [Int.natCast_natAbs] using bound i n
    exact_mod_cast intBound
  have cost : Cost d B (A.c i n) := by
    rw [read]
    simpa only [one_mul] using (Cost.int (u i n) cu).mul (clear _ (mem_image_of_mem c (mem_univ i)))
  exact ⟨(cost.abs_bound pos).trans (Nat.cast_le.mpr Bcap), by
    obtain ⟨z,hz,_⟩ := cost
    exact ⟨z,hz⟩⟩

/-- The two columns of the Fibonacci reduction in the exact data format used
by scalarcells. The coefficients absorb the nonzero basis normalizations. -/
theorem twoSeedData (S : Finset ℕ) (hs : PrimeSet S) (two : 2 ∈ S) (u v : ℕ → ℤ)
    (support : ∀ n, (u n ≠ 0 ∨ v n ≠ 0) → n ∈ mono S)
    (bounded : ∀ n, |u n| ≤ 1 ∧ |v n| ≤ 1) :
    ∃ A : Data (insert 3 S) Bool,
      Function.Injective A.kind ∧ (∃ p, A.WeightBound p) ∧
      (((Function.support u).Infinite ∨ (Function.support v).Infinite) →
        ∃ i, (Scalar.supportedWeights A i).Infinite) ∧
      ∀ n r : ℕ,
        A.columns.psi true n r = (u n:ℚ) * (if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0) ∧
        A.columns.psi false n r = (v n:ℚ) ∧
        A.columns.f true = 4 ∧ A.columns.f false = 1 ∧
        A.columns.order true = 0 ∧ A.columns.order false = 0 := by
  obtain ⟨a,ag,ak,l,ln,lread⟩ := characterFourKind
  obtain ⟨b,bg,bk,m,mn,mread⟩ := lambertKind
  let A : Data (insert 3 S) Bool :=
    { kind := fun i => if i then some a else some b
      c := fun i n => if i then (u n:ℚ) / l else (v n:ℚ) / m
      supported := by
        intro i
        cases i
        · simp [bg]
        · simp only [ite_true,Option.elim_some,ag]
          have f : (4:ℕ).primeFactors = {2} := by
            rw [show (4:ℕ) = 2^2 from rfl, Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),
              Nat.prime_two.primeFactors]
          rw [f,singleton_subset_iff]
          exact mem_insert_of_mem two }
  have ne : a ≠ b := by
    intro e
    have := congrArg BasisSeed.g e
    omega
  have distinct : Function.Injective A.kind := by
    intro i j h
    cases i <;> cases j <;> simp [A,ne,Ne.symm ne] at h ⊢
  let w (i : Bool) := if i then u else v
  let coeff (i : Bool) := if i then l⁻¹ else m⁻¹
  have grow := scaleWeightsBound A w coeff (by intro i n; cases i <;> simp [A,w,coeff,div_eq_mul_inv])
    (by intro i n; cases i <;> first | exact (bounded n).1 | exact (bounded n).2)
  have ab (i : Bool) {n : ℕ} (hn : w i n ≠ 0) : n ∈ Scalar.supportedWeights A i := by
    have nn : u n ≠ 0 ∨ v n ≠ 0 := by
      cases i
      · exact Or.inr hn
      · exact Or.inl hn
    obtain ⟨pos,smooth⟩ := monoSmooth hs (support n nn)
    have cn : A.c i n ≠ 0 := by
      cases i
      · exact div_ne_zero (Int.cast_ne_zero.mpr hn) mn
      · exact div_ne_zero (Int.cast_ne_zero.mpr hn) ln
    exact ⟨pos,fun q hq => mem_insert_of_mem (smooth hq),cn⟩
  refine ⟨A,distinct,grow,fun h => ?_,?_⟩
  · rcases h with h|h
    · exact ⟨true,h.mono (fun _ hx => ab true hx)⟩
    · exact ⟨false,h.mono (fun _ hx => ab false hx)⟩
  · intro n r
    refine ⟨?_,?_,ag,bg,ak,bk⟩
    · change (u n:ℚ) / l * a.entry (r : ZMod a.g) = _
      rw [lread r]
      split_ifs
      · rw [mul_one]
        exact div_mul_cancel₀ _ ln
      · rw [mul_neg, div_mul_cancel₀ _ ln,mul_neg_one]
      · simp
    · change (v n:ℚ) / m * b.entry (r : ZMod b.g) = _
      rw [mread r,div_mul_cancel₀ _ mn]

theorem twoSeedAlphabet (S : Finset ℕ) (hs : PrimeSet S) (two : 2 ∈ S) :
    PrimeSet (insert 3 S) ∧ 2 ≤ (insert 3 S).card := by
  refine ⟨?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.prime_three
    · exact hs p hp
  · have sub : ({2,3} : Finset ℕ) ⊆ insert 3 S := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact mem_insert_of_mem two
      · rw [mem_singleton.mp hq]
        exact mem_insert_self _ _
    exact (by decide : ({2,3} : Finset ℕ).card = 2).ge.trans (card_le_card sub)

end
end I4Descenso.Fib
