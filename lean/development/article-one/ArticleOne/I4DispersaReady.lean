import ArticleOne.I4BaseModuli
import ArticleOne.I4DispersaLimits
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real Filter I4Base.Moduli
variable {S : Alphabet} {p₀ : ℕ} {δ A X : ℝ} {C : ℕ}

def Subpower (m f : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, (f H : ℝ) ≤ (m H : ℝ)^ε

structure Ready (S : Alphabet) (H m b p C : ℕ) (M δ : ℝ) : Prop where
  limits : Limits H m C δ
  sm : 14*S.card*M ≤ (m : ℝ)^(δ/8)
  large : 16 ≤ (m : ℝ)^(δ/8)
  db : (b : ℝ) ≤ (m : ℝ)^(δ/8)
  prime : (p : ℝ) ≤ (m : ℝ)^(δ/8)
  gaps : SmoothGaps S C ((m : ℝ)^δ)
  pow : ∀ i : S, (i.val : ZMod m)^period m = 1
  occupied : ∃ T : Finset (ZMod m), (T.card : ℝ) ≤ (m : ℝ)^(δ/8) ∧
    ∀ n : ℕ, Smooth S n → (n : ZMod m) ∈ T

theorem Scheme.ready (s : Scheme S p₀) (hs : PrimeSet S)
    (logs : LinearLogs S A X) (ha : 0 ≤ A) (hc : 2*A ≤ C)
    (M : ℝ) (hd : 0 < δ) (b p : ℕ → ℕ)
    (db : Subpower s.m b) (pr : Subpower s.m p) :
    ∀ᶠ H in atTop, Ready S H (s.m H) (b H) (p H) (C+1) M δ := by
  let ε := δ/8
  have he : 0 < ε := by unfold ε; positivity
  have pos : 0 < (S.card : ℝ)+1 := by positivity
  have grow := (tendsto_rpow_atTop he).comp s.grow
  filter_upwards [s.limits (C+1) hd,db ε he,pr ε he,
    grow.eventually (eventually_ge_atTop (14*S.card*M)),
    grow.eventually (eventually_ge_atTop 16),
    ((tendsto_rpow_atTop hd).comp s.grow).eventually (eventually_ge_atTop (max X (exp 1))),
    s.residues (ε/(S.card+1)) (div_pos he pos)] with H l x y sm big threshold res
  obtain ⟨pow,T,bound,all⟩ := res
  refine ⟨l,sm,big,x,y,gapsFromLogs hs logs ha hc threshold,pow,T,bound.trans ?_,all⟩
  apply Real.rpow_le_rpow_of_exponent_le l.hm
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  change ε*S.card ≤ ε*(S.card+1)
  linarith

theorem uniformReady (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LinearLogs S A X) (ha : 0 ≤ A) (hc : 2*A ≤ C)
    (M : ℝ) (hd : 0 < δ) :
    ∃ s : Scheme S p₀, ∀ b p : ℕ → ℕ, Subpower s.m b → Subpower s.m p →
      ∀ᶠ H in atTop, Ready S H (s.m H) (b H) (p H) (C+1) M δ := by
  obtain ⟨s⟩ := scheme hs hp out
  exact ⟨s,s.ready hs logs ha hc M hd⟩
end I4Dispersa
