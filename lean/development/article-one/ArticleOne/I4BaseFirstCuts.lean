import ArticleOne.I4BaseFirst
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter Asymptotics
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {p₀ : ℕ} {ε κ : ℝ} {τ : K →+* ℂ} {α : K}

theorem firstCuts (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (ind : IndependentClasses B)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (small : 3*(nEmb K:ℝ)*ε < κ) (β : J → K) :
    ∃ (δ G : ℝ) (s : Scheme S p₀) (L T : ℕ → ℝ),
      0 < δ ∧ 0 ≤ G ∧ Tiny s.m L ∧ L ≥ 0 ∧ T =o[atTop] (fun H => (H:ℝ)) ∧ T ≥ 0 ∧
      (∀ H, Nonempty (DenHouse (shift B (lowerCut H (s.m H)) α β) (T H))) ∧
      Subpower s.m (fun H => cost S (s.m H) w.d) ∧
      ∀ A : ℝ, 0 ≤ A → ∀ u : ℕ, ∃ p : ℕ → ℕ, Subpower s.m p ∧
        ∀ᶠ H in atTop, (p H).Prime ∧ before S (Fintype.card J) A u (s.m H) < p H ∧
          ¬ p H ∣ w.a ∧ ∃ P : SectionBasis B (s.m H) w.d,
            Holds P H (degree A u P.R) δ ∧ Evaluated P (lowerCut H (s.m H)) τ α β G ∧
            Nonempty (DenHouse (fun x : J × Fin P.R => P.J x.1 x.2) (L H)) ∧
            Nonempty (Residual K w.a (p H)
              (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det) ∧
            Strong P H (degree A u P.R) δ ε κ τ α := by
  obtain ⟨δ,G,s,L,T,dp,g,l,ln,t,tn,r,c,h⟩ :=
    w.cuts hs hp out logs ind τ α (eq.trans_lt (exp_lt_one_iff.mpr (by linarith))) β
  refine ⟨δ,G,s,L,T,dp,g,l,ln,t,tn,r,c,fun A ha u => ?_⟩
  obtain ⟨p,sp,v⟩ := h A ha u
  refine ⟨p,sp,?_⟩
  filter_upwards [v,uniformFirst w hs s dp ep kp eq small (beforeSmall s (Fintype.card J) ha u)]
    with H a b
  obtain ⟨pr,lt,n,P,ct,ev,j,res⟩ := a
  have le : degree A u P.R ≤ before S (Fintype.card J) A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.count) (by positivity))
  exact ⟨pr,lt,n,P,ct,ev,j,res,b P _ le ct ev⟩
end I4Base.First
