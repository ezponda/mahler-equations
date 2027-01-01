import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaCramer
import ArticleOne.I4BaseAway
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli I4Base.Reduction MvPowerSeries
open scoped Classical
variable {S : Alphabet} {F ι I : Type} [Field F] [NumberField F] [Fintype ι] [Fintype I]
  {m d p₀ H p a : ℕ} {M ε δ : ℝ} {B : ι → MvPowerSeries S F}

theorem SectionBasis.fromResidual
    (P : SectionBasis B m d) (g : I4Base.Moduli.Good S p₀ M ε m)
    (contact : ContactFor S H m (cost S m d) p δ)
    (C : ι → MvPowerSeries S (Away F a))
    (D : MvPolynomial S (Away F a)) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (h : ∀ i, ∃ N : MvPolynomial S (Away F a), N.totalDegree ≤ d ∧
      (D : MvPowerSeries S (Away F a))*C i = N)
    (q : ℕ) (hp : p.Prime) (lt : q < p) (τ : F →+* ℂ) (ha : 0 < a)
    (link : ∀ i, MvPowerSeries.map (complex τ ha) (C i) = MvPowerSeries.map τ (B i))
    (place : Residual F a p (minor (sections m P.res (C ∘ P.src)) P.row).det)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ q)
    (z : I → ℂ) (hz : z ≠ 0) :
    ∃ i ≤ ⌊Real.exp (upperCut H m δ)⌋₊/2, PowerSeries.coeff i
      (auxiliary (genuine (sections m P.res (B ∘ P.src)) (lowerCut H m) τ) t e z) ≠ 0 := by
  letI : Field place.k := place.field
  letI : CharP place.k p := place.char
  letI : Fact p.Prime := ⟨hp⟩
  have eq : genuine (sections m P.res (C ∘ P.src)) (lowerCut H m) (complex τ ha) =
      genuine (sections m P.res (B ∘ P.src)) (lowerCut H m) τ := by
    funext j
    apply PowerSeries.ext
    intro n
    simp only [genuine,PowerSeries.coeff_mk,cut]
    split
    · rename_i h
      let x := Function.invFun (index S) n
      change complex τ ha (if (index S x : ZMod m) = P.res j then coeff x (C (P.src j)) else 0) =
        τ (if (index S x : ZMod m) = P.res j then coeff x (B (P.src j)) else 0)
      split
      · simpa only [coeff_map] using congrArg (coeff x) (link (P.src j))
      · simp
    · simp
  rw [← eq]
  exact P.contact g contact C D hd dd h q hp lt place.red place.onto
    (complex τ ha) (faithful τ ha) place.nz t e inj bounds z hz
end I4Dispersa
