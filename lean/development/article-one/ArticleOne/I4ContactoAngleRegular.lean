import ArticleOne.I4ContactoAngleMass
open Matrix ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
variable {ι σ : Type} {S : Alphabet} {ν : ℝ}

theorem rayRegular (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
    (I : Finset ι) (pos : 0 < ν) :
    ∀ᶠ M : ℝ in atTop, ∀ (J : Finset σ) (D : σ → ι → ℕ) (C R H : ℕ) (B : ℝ),
      0 < C → 0 < R →
      (∀ j ∈ J, ∀ i ∈ I, 0 < D j i ∧ D j i ≤ R ∧ (D j i).primeFactors ⊆ S) →
      let n := Fintype.card (Option ↥I)
      let k := Fintype.card (Equiv.Perm (Option ↥I))
      ((C^n)^k:ℕ) ≤ M^ν → k*(C*R)^n ≤ H → ((k*(C*R)^n:ℕ):ℝ) ≤ B →
      (∀ (e : Option ↥I ↪ ↥J) (A : Matrix (Option ↥I) (Option ↥I) ℤ),
        (∀ i, rayRow I D C (e i).val (A i)) →
        ∀ u v, u ≠ v → M^(ν+1) < (bandRatioHeight (signedTerm A u) (signedTerm A v):ℝ)) →
      regularRows J I (rayRow I D C) H B := by
  filter_upwards [nonsingular (ι:=Option ↥I) hs arith pos] with M det
  intro J D C R H B pc pr data n k mass big cap sep e A row
  have fact (u v) : ∃ c d : ℕ, (A u v).natAbs = c*d ∧ 0 < c ∧ c ≤ C ∧
      0 < d ∧ d ≤ R ∧ d.primeFactors ⊆ S := by
    obtain ⟨c,h,z,g⟩ := row u
    cases v with
    | none =>
      exact ⟨_,1,by rw [z,mul_one],Int.natAbs_pos.mpr (h none).1,(h none).2,one_pos,pr,by simp⟩
    | some i =>
      refine ⟨(c (some i)).natAbs,D (e u) i,?_,Int.natAbs_pos.mpr (h _).1,(h _).2,
        data _ (e u).property _ i.property⟩
      rw [g,Int.natAbs_mul,Int.natAbs_natCast]
  have size (u v) : (A u v).natAbs ≤ C*R := by
    obtain ⟨c,d,t,_,l,_,r,_⟩ := fact u v
    exact t.le.trans (Nat.mul_le_mul l r)
  refine ⟨det A ?_ ?_ (sep e A row),(detCap A size).trans big,?_⟩
  · intro u v
    obtain ⟨c,d,t,l,_,r,_⟩ := fact u v
    exact Int.natAbs_pos.mp (t.symm ▸ Nat.mul_pos l r)
  · refine (Nat.cast_le.mpr (detMass A ?_)).trans mass
    intro u v
    obtain ⟨c,d,t,l,m,r,_,s⟩ := fact u v
    exact ⟨c,d,t,l,m,r,s⟩
  intro i
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact (Nat.cast_le.mpr (adjCap A (Nat.mul_pos pc pr) size _ _)).trans cap
