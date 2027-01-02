import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoTheorem
import ArticleOne.I4DescensoGradient
namespace I4Descenso
open ArticleI ArticleI.Manuscript Real Filter Finset PowerSeries
open scoped Classical
noncomputable section

theorem unitMass {S : Alphabet} {n : ℕ} (p : 0 < n) (sm : n.primeFactors ⊆ S) :
    outsideBandMass S n = 1 := by
  simpa [outsideBandMass] using windowOutsideMassMultiply S (by decide : 0 < 1) p sm

theorem positiveBlock [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B C : ℕ)
    (cp : 1 ≤ C) (δ : ℝ) (dp : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ {I : Type} (A : Finset I) (y : I → ℕ), A.card ≤ B →
      (∀ i ∈ A, 0 < y i) → (∀ i ∈ A, outsideBandMass S (y i) ≤ C) →
      ∑ i ∈ A, y i = Q → ∀ i ∈ A, (Q:ℝ) ≤ (Q:ℝ)^(δ/2)*y i := by
  have g : 0 < δ/4 := by positivity
  have ev := windowUniformBlockRatios S (B+1)
    (fun n _ => arithmetic S hs n) (δ/4) (δ/4) g g
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop g).eventually_ge_atTop
      ((C^(B+1):ℕ):ℝ)),eventually_gt_atTop (0:ℕ)] with Q rat big qp
  intro sm I A y card pos cost sum i hi
  let z : Option I → ℤ := fun o => o.elim (-(Q:ℤ)) (fun k => (y k:ℤ))
  let emb : I ↪ Option I := ⟨some,fun _ _ => Option.some.inj⟩
  let b := A.map emb
  have nd : none ∉ b := by simp [b,emb]
  have read : ∑ k ∈ b, z k = Q := by
    rw [show b = A.map emb from rfl,sum_map]
    change ∑ k ∈ A, (y k:ℤ) = Q
    exact_mod_cast sum
  have hpos (k) (hk : k ∈ b) : 0 < z k := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    change 0 < (y j:ℤ); exact_mod_cast pos j hj
  have minimal (a : Finset (Option I)) (sub : a ⊂ b) : ∑ k ∈ a, z k ≠ Q := by
    obtain ⟨j,hj,ne⟩ := Set.not_subset.mp sub.2
    have mem : j ∈ b \ a := mem_sdiff.mpr ⟨hj,ne⟩
    have tot := sum_sdiff sub.1 (f := z)
    have low := (hpos j hj).trans_le (single_le_sum (f := z)
      (fun k hk => (hpos k (mem_sdiff.mp hk).1).le) mem)
    omega
  have len : (insert none b).card ≤ B+1 := by rw [card_insert_of_notMem nd]; simpa [b]
  have nz (k) (hk : k ∈ insert none b) : z k ≠ 0 := by
    rcases mem_insert.mp hk with rfl|mem
    · simp [z,qp.ne']
    exact (hpos k mem).ne'
  have bound : ∏ k ∈ insert none b, outsideBandMass S (z k).natAbs ≤ C^(B+1) := by
    calc
      _ ≤ ∏ _k ∈ insert none b, C := by
        apply Finset.prod_le_prod
        intro k hk
        rcases mem_insert.mp hk with rfl|mem
        · simpa [z,unitMass qp sm] using cp
        obtain ⟨j,hj,rfl⟩ := mem_map.mp mem
        change outsideBandMass S (y j:ℤ).natAbs ≤ C
        simpa using cost j hj
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right cp len
  have hi' : some i ∈ insert none b := mem_insert_of_mem (mem_map_of_mem emb hi)
  have h := rat z _ len nz (withCenter z b none nd Q rfl read minimal)
    ((Nat.cast_le.mpr bound).trans big) none (mem_insert_self _ _) (some i) hi'
  rw [show δ/4+δ/4 = δ/2 by ring] at h
  have size := ratioSize (z none) (z (some i)) (nz _ hi')
  rw [show (z none).natAbs = Q by simp [z],show (z (some i)).natAbs = y i by simp [z]] at size
  exact (show (Q:ℝ) ≤ (bandRatioHeight (z none) (z (some i)):ℝ)*y i by exact_mod_cast size).trans
    (mul_le_mul_of_nonneg_right h (by positivity))
end
end I4Descenso
