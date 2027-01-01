import ArticleOne.I4DescensoBinet
namespace I4Descenso.Fib
open Real
noncomputable section
open scoped Classical
def c (T : Set ℕ) (n : ℕ) : ℤ := if n ∈ T ∧ Even n ∧ 0 < n then 1 else 0
def o (T : Set ℕ) (n : ℕ) : ℤ := if n ∈ T ∧ ¬Even n then 1 else 0
def shifted (T : Set ℕ) (n : ℕ) : ℤ := if Even n then c T (n/2) else 0
def weight (T : Set ℕ) (n : ℕ) := c T n - shifted T n

theorem major (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (bound : ∀ n, f n ≤ t^n / (1-t)) : Summable f :=
  Summable.of_nonneg_of_le hf bound ((summable_geometric_of_lt_one tp.le tl).div_const _)

theorem hs : Summable H := by
  have ht := tp
  have lt := tl
  apply major
  · intro n
    exact div_nonneg (pow_nonneg ht.le _) (sub_nonneg.mpr (pow_le_one₀ ht.le lt.le))
  intro n
  by_cases hn : n = 0
  · simp only [hn,H,pow_zero,sub_self,div_zero]
    exact div_nonneg (by norm_num) (by linarith)
  exact div_le_div_of_nonneg_left (pow_nonneg ht.le _) (by linarith)
    (sub_le_sub_left (pow_le_of_le_one ht.le lt.le hn) _)

theorem os : Summable chi := by
  have ht := tp
  apply major
  · intro n; unfold chi; positivity
  intro n
  exact div_le_div_of_nonneg_left (pow_nonneg ht.le _) (sub_pos.mpr tl) (by nlinarith [sq_nonneg (t^n)])

theorem mask (f : ℕ → ℝ) (hf : Summable f) (g : ℕ → ℤ)
    (hg : ∀ n, g n = 0 ∨ g n = 1) : Summable fun n => (g n:ℝ)*f n := by
  apply Summable.of_norm_bounded hf.abs
  intro n
  rcases hg n with h|h <;> simp [h]

theorem series (T : Set ℕ) :
    HasSum (fun n : ℕ => if n ∈ T then 1 / (Real.sqrt 5 * n.fib : ℝ) else 0)
      ((∑' n, (o T n:ℝ)*chi n) + ∑' n, (weight T n:ℝ)*H n) := by
  have hc := mask H hs (c T) (by intro n; unfold c; split <;> simp)
  have ho := mask chi os (o T) (by intro n; unfold o; split <;> simp)
  have hd := mask H hs (shifted T) (by intro n; unfold shifted c; split_ifs <;> simp)
  have inj : Function.Injective (fun n : ℕ => 2*n) := by intro a b h; dsimp at h; omega
  have sh := hd.hasSum
  rw [← inj.hasSum_iff (by
    intro n h
    have ne : ¬ Even n := fun ⟨k,hk⟩ => h ⟨k,by dsimp; omega⟩
    simp [shifted,ne])] at sh
  have sm := ho.hasSum.add (hc.hasSum.sub sh)
  simp only [weight,Int.cast_sub,sub_mul]
  rw [hc.tsum_sub hd]
  convert sm using 1
  funext n
  simp only [Function.comp_apply,shifted,even_two_mul,
    ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  by_cases hn : n = 0
  · simp [hn,o,c]
  rw [split n (Nat.pos_of_ne_zero hn)]
  unfold o c
  split_ifs <;> simp_all [Nat.pos_of_ne_zero hn]

def row (T : Set ℕ) (i j : ℕ) : ℤ := if (2*i+1)*2^j ∈ T then 1 else 0

theorem rowOdd (T : Set ℕ) (i : ℕ) : o T (2*i+1) = row T i 0 := by
  have h : ¬ Even (2*i+1) := by rintro ⟨k,hk⟩; omega
  simp [o,row,h]

theorem rowEven (T : Set ℕ) (i j : ℕ) :
    c T ((2*i+1)*2^j) = evenPart (row T) i j := by
  cases j with
  | zero =>
    have h : ¬ Even (2*i+1) := by rintro ⟨k,hk⟩; omega
    simp [c,evenPart,h]
  | succ j =>
    have h : Even ((2*i+1)*2^(j+1)) := by
      rw [pow_succ,← mul_assoc,mul_comm _ 2]; exact even_two_mul _
    simp [evenPart,c,row,h,show 0 < (2*i+1)*2^(j+1) by positivity]

theorem rowDelta (T : Set ℕ) (i j : ℕ) :
    weight T ((2*i+1)*2^(j+1)) = delta (row T) i j := by
  have eq : (2*i+1)*2^(j+1) = 2*((2*i+1)*2^j) := by ring
  rw [weight,rowEven,shifted,eq]
  simp only [even_two_mul,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 2),rowEven]
  simp [evenPart,delta]

theorem stabilize (T : Set ℕ) (a : (Function.support (o T)).Finite)
    (b : (Function.support (weight T)).Finite) : Tails (row T) := by
  obtain ⟨N,hN⟩ := (a.union b).bddAbove
  apply (finiteChanges _).mp
  refine ⟨N+1,?_,?_⟩
  · intro i hi
    rw [← rowOdd]
    by_contra h
    have := hN (show 2*i+1 ∈ Function.support (o T) ∪ Function.support (weight T) from Or.inl h)
    omega
  intro i j h
  rw [← rowDelta]
  by_contra ne
  have bound := hN (show (2*i+1)*2^(j+1) ∈ Function.support (o T) ∪ Function.support (weight T)
    from Or.inr ne)
  have e := Nat.lt_two_pow_self (n := j+1)
  have m := Nat.mul_le_mul (show 1 ≤ 2*i+1 by omega) (le_refl (2^(j+1)))
  have l := Nat.mul_le_mul (le_refl (2*i+1)) (show 1 ≤ 2^(j+1) by omega)
  simp only [one_mul,mul_one] at m l
  omega

theorem reciprocal (T : Set ℕ) :
    HasSum (fun n : ℕ => if n ∈ T then (n.fib : ℝ)⁻¹ else 0)
      (Real.sqrt 5 * ((∑' n, (o T n:ℝ)*chi n) + ∑' n, (weight T n:ℝ)*H n)) := by
  convert (series T).mul_left (Real.sqrt 5) using 1
  funext n
  split
  · rw [one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  · simp

end
end I4Descenso.Fib
