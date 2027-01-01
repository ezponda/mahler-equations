import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaJBound
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real I4Base.Reduction ArticleI Filter
open scoped NumberField Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {S : Alphabet}
    {B : ι → MvPowerSeries S F} {p₀ : ℕ}

theorem DenHouse.mono {α : Type} {x : α → F} {L T : ℝ} (h : DenHouse x L) (le : L ≤ T) :
    Nonempty (DenHouse x T) := by
  refine ⟨⟨h.q,h.pos,h.bound.trans (exp_le_exp.mpr le),fun i => ?_⟩⟩
  obtain ⟨y,e,b⟩ := h.scaled i
  exact ⟨y,e,fun τ => (b τ).trans (exp_le_exp.mpr le)⟩

theorem uniformJ (w : Model B) (s : Scheme S p₀) :
    ∃ L : ℕ → ℝ, Tiny s.m L ∧ (∀ H, 0 ≤ L H) ∧
      ∀ H, ∀ P : SectionBasis B (s.m H) w.d,
        Nonempty (DenHouse (fun x : ι × Fin P.R => P.J x.1 x.2) (L H)) := by
  obtain ⟨C,cp,h⟩ := modelEntries w
  let r (H : ℕ) := (cost S (s.m H) (Fintype.card ι) : ℝ)
  let n (H : ℕ) := 2*cost S (s.m H) w.d + 1
  let l (H : ℕ) := (n H:ℝ)*log C
  have grow : Tendsto s.m atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [s.grow.eventually (eventually_ge_atTop (N:ℝ))] with H e
    exact_mod_cast e
  have tr : Tiny s.m r := s.costSmall _
  have tb : Tiny s.m (fun H => (cost S (s.m H) w.d : ℝ)) := s.costSmall _
  have tl : Tiny s.m l := by
    have q := ((tinyConst grow 2).mul tb grow (fun _ => Nat.cast_nonneg _)).add (tinyConst grow 1) grow
    simpa [l,n] using q.mul (tinyConst grow (log C)) grow (fun _ => log_nonneg cp)
  have pl (H) : 0 ≤ l H := mul_nonneg (Nat.cast_nonneg _) (log_nonneg cp)
  have pr (H) : 0 ≤ r H := Nat.cast_nonneg _
  refine ⟨fun H => JCost F (r H) (l H),?_,?_,?_⟩
  · exact (tinyConst grow ((nEmb F:ℝ)+1)).mul
      (tr.mul (tr.add tl grow) grow (fun H => add_nonneg (pr H) (pl H))) grow
      (fun H => mul_nonneg (pr H) (add_nonneg (pr H) (pl H)))
  · intro H
    exact mul_nonneg (by positivity) (mul_nonneg (pr H) (add_nonneg (pr H) (pl H)))
  · intro H P
    obtain ⟨c,nz,bd⟩ := h (n H)
    obtain ⟨b⟩ := P.jBound c nz (l H) (pl H)
      (fun i j => bd i _ (Nat.lt_succ_of_le (P.rangeRow j).2))
    have hr : (P.R : ℝ) ≤ r H := Nat.cast_le.mpr
      (P.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)))
    apply b.mono
    unfold JCost
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr (by linarith)
      (add_nonneg (Nat.cast_nonneg _) (pl H)) (pr H)) (by positivity)
end I4Dispersa
