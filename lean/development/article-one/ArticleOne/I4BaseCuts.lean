import ArticleOne.I4BaseTau
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries Asymptotics
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {p₀ m d : ℕ}

def Evaluated (P : SectionBasis B m d) (U : ℝ) (τ : K →+* ℂ) (α : K) (β : J → K)
    (G : ℝ) : Prop :=
  (∀ j, Summable (fun n => ‖term (cols P) U τ α j n‖) ∧ ‖value (cols P) U τ α j‖ ≤ G) ∧
  ∀ i, xi B τ α β i = τ (shift B U α β i) + ∑ j, τ (P.J i j) * value (cols P) U τ α j

theorem Evaluated.hasSum {P : SectionBasis B m d} {U G : ℝ} {τ : K →+* ℂ}
    {α : K} {β : J → K} (h : Evaluated P U τ α β G) (j : Fin P.R) :
    HasSum (fun n => PowerSeries.coeff n (genuine (cols P) U τ j) * τ α ^ n)
      (value (cols P) U τ α j) := by
  simp only [genuine,PowerSeries.coeff_mk]
  exact (h.1 j).1.of_norm.hasSum

theorem Model.evaluated (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀)
    (τ : K →+* ℂ) (α : K) (inside : ‖τ α‖ < 1) (β : J → K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ H in atTop, ∀ P : SectionBasis B (s.m H) w.d,
      Evaluated P (lowerCut H (s.m H)) τ α β G := by
  obtain ⟨G,g,b⟩ := w.uniform hs τ α inside
  let M := ∑ i : S, log (primes S i)
  have nn (i : S) : 0 ≤ log (primes S i) :=
    log_nonneg (by exact_mod_cast (hs i i.property).one_lt.le)
  have hm : 0 ≤ M := sum_nonneg (fun i _ => nn i)
  have l (i : S) : log (primes S i) ≤ M :=
    single_le_sum (f := fun i : S => log (primes S i)) (fun i _ => nn i) (mem_univ i)
  refine ⟨G,g,?_⟩
  filter_upwards [s.cutSmall w.d M] with H h P
  exact ⟨b P _,w.identity hs P hm l h τ α inside β⟩

theorem Model.cuts (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (ind : IndependentClasses B)
    (τ : K →+* ℂ) (α : K) (inside : ‖τ α‖ < 1) (β : J → K) :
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
              (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det) := by
  obtain ⟨δ,dp,s,c,h⟩ := w.degreeContact hs hp out logs ind
  obtain ⟨G,g,b⟩ := w.evaluated hs s τ α inside β
  obtain ⟨T,ts,tn,t⟩ := w.tau hs s α β
  obtain ⟨L,ls,ln,j⟩ := uniformJ w s
  refine ⟨δ,G,s,L,T,dp,g,ls,ln,ts,tn,t,c,fun A ha u => ?_⟩
  obtain ⟨p,sp,r⟩ := h A ha u
  refine ⟨p,sp,?_⟩
  filter_upwards [r,b] with H z v
  obtain ⟨pr,lt,a,P,ct,nz⟩ := z
  exact ⟨pr,lt,a,P,ct,v P,j H P,nz⟩
end I4Base.Reduction
