import ArticleOne.I4BaseShift
import ArticleOne.I4BaseLittle
import ArticleOne.I4BaseValues
import ArticleOne.I4DispersaUniformJ
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries Asymptotics
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {p₀ : ℕ}

theorem Model.tau (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀) (α : K) (β : J → K) :
    ∃ L : ℕ → ℝ, L =o[atTop] (fun H => (H:ℝ)) ∧ (∀ H, 0 ≤ L H) ∧ ∀ H,
      Nonempty (DenHouse (shift B (lowerCut H (s.m H)) α β) (L H)) := by
  obtain ⟨D,C,dp,l,v⟩ := w.shiftHeight hs α β
  have cp := (show (1:ℝ) ≤ D by exact_mod_cast dp).trans l
  let L := fun H => log C * lengthAt s H
  have eq (H) : exp (L H) = C ^ lengthAt s H := by
    unfold L
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le cp)]
  refine ⟨L,(lengthSmall s).const_mul_left _,fun H => mul_nonneg (log_nonneg cp) (Nat.cast_nonneg _),
    fun H => ⟨⟨D^lengthAt s H,pow_pos dp _,?_,?_⟩⟩⟩
  · rw [eq,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) l _
  · intro i
    obtain ⟨y,e,b⟩ := v (lowerCut H (s.m H)) i
    rw [Nat.cast_pow]
    exact ⟨y,e.symm,fun τ => by rw [eq]; exact b τ⟩

theorem Model.degreeContact (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (ind : IndependentClasses B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : Scheme S p₀,
      Subpower s.m (fun H => cost S (s.m H) w.d) ∧
      ∀ A : ℝ, 0 ≤ A → ∀ u : ℕ, ∃ p : ℕ → ℕ, Subpower s.m p ∧
        ∀ᶠ H in atTop, (p H).Prime ∧ before S (Fintype.card J) A u (s.m H) < p H ∧
          ¬ p H ∣ w.a ∧ ∃ P : SectionBasis B (s.m H) w.d, Holds P H (degree A u P.R) δ ∧
          Nonempty (Residual K w.a (p H)
            (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det) := by
  obtain ⟨δ,dp,s,c,h⟩ := w.contact hs hp out logs ind
  refine ⟨δ,dp,s,c,fun A ha u => ?_⟩
  obtain ⟨p,sp,t⟩ := h _ (beforeSmall s (Fintype.card J) ha u)
  refine ⟨p,sp,?_⟩
  filter_upwards [t] with H z
  obtain ⟨pr,lt,a,P,b,r⟩ := z
  exact ⟨pr,lt,a,P,after P ha u b,r⟩
end I4Base.Reduction
