import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaEventual
import ArticleOne.I4BaseThrough
import ArticleOne.I4BaseCuts
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

open ArticleI Asymptotics Filter
variable {S : Alphabet} {p₀ : ℕ}

variable {ι : Type} [Fintype ι] {B : ι → MvPowerSeries S K}

theorem toBox (P : SectionBasis B m d) {q v : ℕ} {ε Y : ℝ} {W : MvPolynomial (Fin P.R) K}
    (b : Exact P.res H q v D α (ε*m) Y W) :
    ∃ (x : Idx P.R q H m → ℤ) (V : MvPolynomial (Fin P.R) K),
      I4Base.First.Box P H q ε (time P.res) expo x ∧ V.totalDegree ≤ q-v ∧ PolyHouse V Y ∧
      MvPolynomial.C ((D:K)^H) * (∑ i, monomial (expo i) (α^(time P.res i)*(x i:K))) = W*V := by
  obtain ⟨x,V,n,b,g,h,e⟩ := b
  refine ⟨x,V,⟨inject _,fun i => ⟨(admissible P.res i).1,(admissible P.res i).2.1⟩,
    ?_,b,n⟩,g,h,(evalP_eq P.res x).symm.trans e⟩
  intro i
  rw [sum_subset (subset_univ (expo i).support) (by
    intro j _ nj
    simp [Finsupp.notMem_support_iff.mp nj])]
  exact (admissible P.res i).2.2

theorem exactCuts [Nonempty ι] (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime)
    (out : p₀ ∉ S) (logs : LogInput S) (ind : IndependentClasses B)
    (τ : K →+* ℂ) (inside : ‖τ α‖ < 1) (β : ι → K) :
    ∃ (δ G b C : ℝ) (D : ℕ) (s : Scheme S p₀),
      0 < δ ∧ 0 ≤ G ∧ 0 < D ∧ (D:ℝ) ≤ C ∧ Sized ((D:K)*α) C ∧
      ∀ (A ε C₂ : ℝ), 1 ≤ A → 0 < ε → 0 ≤ C₂ → log C < C₂ →
      4*dim K*(C₂+1)/ε < A → ∀ u : ℕ,
      ∃ E : ℕ → ℝ, E =o[atTop] (fun H => (H:ℝ)) ∧ ∀ᶠ H in atTop,
        ∃ (_ : NeZero (s.m H)) (P : SectionBasis B (s.m H) w.d),
          Holds P H (degree A u P.R) δ ∧ Evaluated P (lowerCut H (s.m H)) τ α β G ∧
          Witness P H D u α β A ε C₂ (E H) b := by
  obtain ⟨δ,G,s,L,T,p,g,_,_,_,_,_,_,c⟩ := w.cuts hs hp out logs ind τ α inside β
  obtain ⟨D,C,dp,dc,al⟩ := finiteSized ({α} : Finset K)
  obtain ⟨k⟩ := costs K
  refine ⟨δ,G,k.B+log 2,C,D,s,p,g,dp,dc,al α (by simp),?_⟩
  intro A ε C₂ a ep cp cl gap' u
  obtain ⟨_,_,h⟩ := c A (by linarith) u
  obtain ⟨E,o,e⟩ := eventualExact w hs s β k dp dc (al α (by simp)) a ep cp cl gap' u
  refine ⟨E,o,?_⟩
  filter_upwards [h,e,s.good 1 one_pos] with H j z good
  obtain ⟨_,_,_,P,ct,ev,_⟩ := j
  letI : NeZero (s.m H) := ⟨good.pos.ne'⟩
  exact ⟨inferInstance,P,ct,ev,z P⟩
end Boxes
end I4Dispersa
