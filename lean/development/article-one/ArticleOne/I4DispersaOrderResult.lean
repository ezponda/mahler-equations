import ArticleOne.I4BaseModuli
import ArticleOne.I4DispersaUniform
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real Filter
variable {S : Alphabet} {p₀ : ℕ}

def LogInput (S : Alphabet) := ∃ A X : ℝ, 0 ≤ A ∧ LinearLogs S A X

theorem sparseOrder (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : Scheme S p₀, ∀ b p : ℕ → ℕ,
      Subpower s.m b → Subpower s.m p →
      ∀ᶠ H in atTop, ContactFor S H (s.m H) (b H) (p H) δ ∧
        ∃ T : Finset (ZMod (s.m H)), (T.card : ℝ) ≤ (s.m H : ℝ)^(δ/8) ∧
          ∀ n : ℕ, Smooth S n → (n : ZMod (s.m H)) ∈ T := by
  obtain ⟨A,X,ha,hl⟩ := logs
  let C := ⌈2*A⌉₊
  let δ : ℝ := (1/10)/((C : ℝ)+2)
  have hd : 0 < δ := by unfold δ; positivity
  have sm : δ*((C : ℝ)+2) ≤ 1/5 := by
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num
  obtain ⟨M,hm⟩ := (Set.finite_range (fun i : S => log (primes S i))).bddAbove
  exact ⟨δ,hd,eventualContact hs hp out hl ha (Nat.le_ceil _) (le_max_left 0 M)
    (fun i => (hm ⟨i,rfl⟩).trans (le_max_right _ M)) hd sm⟩
end I4Dispersa
