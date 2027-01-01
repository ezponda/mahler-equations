import ArticleOne.I4BaseModel
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet} {p₀ : ℕ}

def Holds {B : J → MvPowerSeries S K} {m d : ℕ} (P : SectionBasis B m d)
    (H q : ℕ) (δ : ℝ) :=
  ∀ (τ : K →+* ℂ) {I : Type} [Fintype I] (t : I → ℕ) (e : I → Fin P.R →₀ ℕ),
    Function.Injective (fun j => (t j,e j)) → (∀ j, t j ≤ H ∧ (e j).degree ≤ q) →
    ∀ z : I → ℂ, z ≠ 0 →
    ∃ i ≤ ⌊Real.exp (upperCut H m δ)⌋₊/2, PowerSeries.coeff i
      (auxiliary (genuine (sections m P.res (B ∘ P.src)) (lowerCut H m) τ) t e z) ≠ 0

theorem Model.contact {B : J → MvPowerSeries S K} (w : Model B)
    (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (ind : IndependentClasses B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : Scheme S p₀,
      Subpower s.m (fun H => cost S (s.m H) w.d) ∧
      ∀ q : ℕ → ℕ, Subpower s.m q → ∃ p : ℕ → ℕ, Subpower s.m p ∧
        ∀ᶠ H in atTop, (p H).Prime ∧ q H < p H ∧ ¬ p H ∣ w.a ∧
          ∃ P : SectionBasis B (s.m H) w.d, Holds P H (q H) δ ∧
          Nonempty (Residual K w.a (p H)
            (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det) := by
  obtain ⟨δ,pδ,s,db,bas,_,ct⟩ := sameScheme hs hp out logs w.E w.he w.de B ind w.orig
  refine ⟨δ,pδ,s,db,fun q sq => ?_⟩
  obtain ⟨p,sp,r⟩ := onBasis s sq w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2) (into K w.ha) w.link bas
  refine ⟨p,sp,?_⟩
  filter_upwards [s.good 1 one_pos,ct p sp,r] with H g c t
  obtain ⟨pr,lt,avoid,P,⟨place⟩⟩ := t
  refine ⟨pr,lt,avoid,P,?_,⟨place⟩⟩
  intro τ I inst
  exact P.fromResidual g c w.C w.D w.hd w.dd w.num (q H) pr lt τ w.ha (w.mapComplex τ) place

end I4Base.Reduction
