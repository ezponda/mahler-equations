import ArticleOne.I4BaseCutHeight
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K}

theorem Model.shiftHeight (w : Model B) (hs : PrimeSet S) (α : K) (β : J → K) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ (D:ℝ) ≤ C ∧ ∀ (U : ℝ) (i : J),
      let N := ⌈exp U⌉₊
      Sized ((D:K)^N*shift B U α β i) (C^N) := by
  obtain ⟨d,X,dp,dx,h⟩ := w.cutSized hs
  obtain ⟨a,Y,ap,ay,t⟩ := finiteSized (insert α (univ.image β))
  have x : (1:ℝ) ≤ X := (show (1:ℝ) ≤ d by exact_mod_cast dp).trans dx
  have y : (1:ℝ) ≤ Y := (show (1:ℝ) ≤ a by exact_mod_cast ap).trans ay
  have xy : 0 ≤ X*Y := mul_nonneg (zero_le_one.trans x) (zero_le_one.trans y)
  refine ⟨d*a,2*(X*Y),Nat.mul_pos dp ap,?_,fun U i => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul dx ay (Nat.cast_nonneg _) (zero_le_one.trans x)).trans (by linarith)
  let N := ⌈exp U⌉₊
  have np : 1 ≤ N := Nat.ceil_pos.mpr (exp_pos _)
  have f : Sized (((d*a:ℕ):K)^N*β i) ((X*Y)^N) := by
    have v := ((sizedNat (K := K) d dx).pow N).mul
      ((t _ (mem_insert_of_mem (mem_image_of_mem β (mem_univ i)))).pad ay np)
    rw [pow_one,← mul_assoc,← mul_pow,← mul_pow] at v
    rw [Nat.cast_mul]; exact v
  have r (n) (l : n < N) : Sized (((d*a:ℕ):K)^N*(cut B 0 n i*α^n)) ((X*Y)^N) := by
    have v := (h i N n l).mul ((t α (mem_insert_self _ _)).pad ay l.le)
    rw [Nat.cast_mul,mul_pow,mul_pow,mul_mul_mul_comm]
    exact v
  dsimp only
  rw [shift,mul_add,mul_sum]
  apply (f.add (sizedRange _ N r)).mono
  rw [mul_pow (2:ℝ) (X*Y),← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg xy _)
  rw [add_comm]
  exact_mod_cast (show N+1 ≤ 2^N from Nat.lt_two_pow_self)
end I4Base.Reduction
