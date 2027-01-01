import ArticleOne.I4DescensoOnestep
import ArticleOne.I4DescensoPlaces
namespace I4Descenso
open NumberField Real Finset PowerSeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {d B : ℕ} {x : ℚ}

def placeDegree (K : Type*) [Field K] [NumberField K] := ∑ v : InfinitePlace K, v.mult

theorem finiteInt (v : FinitePlace K) (z : ℤ) : v (z:K) ≤ 1 := by
  have na : IsNonarchimedean v := fun a b => map_add_le_max v a b
  exact na.apply_intCast_le_one (by simp) (map_one v) (fun a => by simp) (n := z)

omit [NumberField K] in
theorem infiniteInt (v : InfinitePlace K) (z : ℤ) : v (z:K) = z.natAbs := by
  rw [← InfinitePlace.norm_embedding_eq,map_intCast,Nat.cast_natAbs,Int.cast_abs]
  simp

omit [NumberField K] in
theorem infiniteNat (v : InfinitePlace K) (d : ℕ) : v (d:K) = d := by
  simp

theorem finiteLower (v : FinitePlace K) (dp : 0 < d) :
    1 ≤ (d:ℝ)^placeDegree K * v (d:K) := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  have ne : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr dp.ne'
  have vp (w : FinitePlace K) : 0 < w (d:K) := map_pos_of_ne_zero w ne
  have cost := allPlaces (d:K) {v} (fun _ => log d) (fun w => log (w (d:K)))
    (fun w => by rw [infiniteNat,exp_log pos])
    (fun w _ => by rw [exp_log (vp w)]) (fun w _ => by simpa using finiteInt w (d:ℤ)) ne
  rw [sum_singleton,← sum_mul,← Nat.cast_sum] at cost
  have b := exp_le_exp.mpr cost
  rw [exp_zero,exp_add,exp_nat_mul,exp_log pos,exp_log (vp v)] at b
  exact b

theorem Cost.arch (h : Cost d B x) (dp : 0 < d) (v : InfinitePlace K) : v (x:K) ≤ B := by
  obtain ⟨z,eq,cap⟩ := h
  have val := congrArg (fun q : ℚ => v (q:K)) eq
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast,map_mul,infiniteInt,infiniteNat] at val
  exact (le_mul_of_one_le_left (apply_nonneg v (x:K))
    (show (1:ℝ) ≤ d by exact_mod_cast dp)).trans (val.ge.trans (Nat.cast_le.mpr cap))

theorem Cost.finite (h : Cost d B x) (dp : 0 < d) (v : FinitePlace K) :
    v (x:K) ≤ (d:ℝ)^placeDegree K := by
  obtain ⟨z,eq,_⟩ := h
  have val := congrArg (fun q : ℚ => v (q:K)) eq
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast,map_mul] at val
  have le := mul_le_mul_of_nonneg_right (finiteLower v dp) (apply_nonneg v (x:K))
  rw [one_mul,mul_assoc,← val] at le
  exact le.trans (mul_le_of_le_one_right (by positivity) (finiteInt v z))
end
end I4Descenso
