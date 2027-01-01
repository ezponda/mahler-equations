import ArticleOne.I4BaseDegreeChoice
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI Asymptotics
open scoped NumberField Classical Topology
variable {S : Alphabet} {p₀ : ℕ}

def lengthAt (s : Scheme S p₀) (H : ℕ) := ⌈exp (lowerCut H (s.m H))⌉₊

theorem lengthSmall (s : Scheme S p₀) :
    (fun H => (lengthAt s H:ℝ)) =o[atTop] (fun H => (H:ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε e
  have g := ((tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp s.grow)
  have f := Real.tendsto_exp_neg_atTop_nhds_zero.comp g
  filter_upwards [f.eventually (gt_mem_nhds (half_pos e)),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/ε))] with H h p k
  change exp (-((s.m H:ℝ)^(1/10:ℝ))) < ε/2 at h
  have l := (div_le_iff₀ e).mp k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply (Nat.ceil_lt_add_one (exp_pos (lowerCut H (s.m H))).le).le.trans
  rw [lowerCut,sub_eq_add_neg,Real.exp_add,Real.exp_log (show (0:ℝ) < H by exact_mod_cast p)]
  nlinarith only [l,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) H)]
end I4Base.Reduction
