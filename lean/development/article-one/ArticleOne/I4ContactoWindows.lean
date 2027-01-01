import Mathlib.Analysis.Complex.ExponentialBounds
import ArticleOne.I4ContactoBoxScale
open ArticleI Finset Real Filter
open scoped Classical
namespace I4Contacto.Effective
noncomputable section

def level (m : ℕ) := ⌈exp m⌉₊

lemma levelBounds (m : ℕ) :
    0 < level m ∧ level m ≤ 4^m ∧ (m:ℝ) ≤ log (level m) ∧ log (level m) ≤ m+1 := by
  have l : exp m ≤ level m := Nat.le_ceil _
  have p := exp_pos (m:ℝ)
  have h : (0:ℝ) < level m := p.trans_le l
  refine ⟨by exact_mod_cast h,Nat.ceil_le.mpr ?_,?_,?_⟩
  · rw [Nat.cast_pow,show (m:ℝ) = m*1 by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by norm_num;linarith [exp_one_lt_three]) _
  · simpa only [log_exp] using log_le_log p l
  rw [log_le_iff_le_exp h,exp_add]
  have hi : (level m:ℝ) < exp m+1 := Nat.ceil_lt_add_one p.le
  nlinarith [add_one_le_exp (1:ℝ),add_one_le_exp (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]

lemma levelLarge : ∀ᶠ m : ℕ in atTop, m^2 < level m := by
  have t := (tendsto_exp_div_pow_atTop 2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with m h hm
  change (1:ℝ) < exp m/(m:ℝ)^2 at h
  rw [lt_div_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h.trans_le (show exp m ≤ level m from Nat.le_ceil _)

variable {I ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series} {d J : ℕ}

def PackingSupply (a : ∀ i, Data S (f i)) (ι : Type) [Fintype ι] (d J : ℕ) :=
  ∀ᶠ M : ℕ in atTop, ∃ D : ι → ℕ, (∀ i, 0 < D i) ∧
    (∀ t, support a t → level M ≤ t*M^(Fintype.card S+2) → t ≤ J*level M → ∃ i, D i ∣ t) ∧
    NoShort D (limits D d J (level M)) (M^2)

theorem windows (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, Data S (f i)) (pack : PackingSupply a ι d J) (M₀ : ℕ) :
    ∃ start : ℕ, ∀ m : ℕ, start ≤ m →
      ∃ H, Available51 hs a d J M₀ (density (3^Fintype.card ι)) H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+(1:ℝ)*(log m)^(0:ℝ) := by
  apply eventually_atTop.1
  filter_upwards [pack,levelLarge,eventually_ge_atTop M₀,eventually_gt_atTop 0] with m u l b p
  obtain ⟨D,pd,div,gap⟩ := u
  obtain ⟨ph,hi,lo,up⟩ := levelBounds m
  exact ⟨level m,boxScale hs sol a b p l hi pd div gap,ph,lo,by simpa using up⟩
