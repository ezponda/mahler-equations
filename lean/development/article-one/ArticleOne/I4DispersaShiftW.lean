import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaUniformW
import ArticleOne.I4BaseTau
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real I4Base.Reduction ArticleI Filter MvPolynomial Asymptotics
open scoped NumberField Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {S : Alphabet}
    {B : ι → MvPowerSeries S F} {p₀ : ℕ}

theorem shiftW (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀) (α : F) (β : ι → F) (u : ℕ) :
    ∃ E : ℕ → ℝ, E =o[atTop] (fun H => (H:ℝ)) ∧
      ∀ H, ∀ P : SectionBasis B (s.m H) w.d,
      ∃ q : ℕ, 0 < q ∧ ((q^u:ℕ):ℝ) ≤ exp (E H) ∧
      ∀ (A : MvPolynomial ι F) (h : ℝ), A ≠ 0 → A.totalDegree ≤ u →
      (∀ a ∈ A.support, IntegralHouse (A.coeff a) h) →
      let W := transformed q u (shift B (lowerCut H (s.m H)) α β) P.J A
      W.totalDegree = A.totalDegree ∧ W ≠ 0 ∧ PolyHouse W (h+E H) ∧
        ∃ V : MvPolynomial (Fin P.R) (𝓞 F), MvPolynomial.map (algebraMap (𝓞 F) F) V = W := by
  obtain ⟨T,t,_,d⟩ := w.tau hs s α β
  obtain ⟨E,e,b⟩ := uniformW w s u T t
  exact ⟨E,e,fun H P => b H P _ (d H).some⟩
end I4Dispersa
