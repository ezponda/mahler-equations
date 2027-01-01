import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaRemainder
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli I4Base.Norm
open scoped Classical
variable {S : Alphabet} {F ι : Type} [Field F] [Fintype ι] {m d p₀ : ℕ} {M ε : ℝ}

abbrev cost (S : Alphabet) (m d : ℕ) := costBound S (period m) d

structure SectionBasis (B : ι → MvPowerSeries S F) (m d : ℕ) extends Pick B m (cost S m d) where
  P : ι → MvPolynomial S F
  deg : ∀ i, (P i).totalDegree ≤ cost S m d
  eq : ∀ i, B i = ∑ j, J i j • sections m res (B ∘ src) j + (P i : MvPowerSeries S F)
  full : LinearIndependent F J

theorem basisAt (g : I4Base.Moduli.Good S p₀ M ε m)
    (D : MvPolynomial S F) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (B : ι → MvPowerSeries S F) (ind : IndependentClasses B)
    (h : ∀ i, ∃ N : MvPolynomial S F, N.totalDegree ≤ d ∧ (D : MvPowerSeries S F)*B i = N) :
    Nonempty (SectionBasis B m d) := by
  letI : NeZero (period m) := ⟨g.period_pos.ne'⟩
  obtain ⟨x⟩ := pick B (cost S m d) g.residues
  obtain ⟨_,_,one,db,_,bn⟩ := atScale g D hd dd B h
  let E := den (period m) D
  have nz : E ≠ 0 := by intro z; change E.coeff 0 = 1 at one; simp [z] at one
  let C := sections m x.res (B ∘ x.src)
  have cn (j : Fin x.R) : ∃ A : MvPolynomial S F, A.totalDegree ≤ cost S m d ∧
      (E : MvPowerSeries S F)*C j = A := by
    obtain ⟨N,dn,e⟩ := h (x.src j)
    obtain ⟨le,eq⟩ := sectionNum g D N dd dn _ e (x.res j)
    exact ⟨_,le.trans (Nat.mul_le_mul_left _ (le_max_right 1 d)),eq⟩
  choose P deg eq using fun i => remainder E nz db (B i) C (x.J i) (bn i) cn (x.matchRows i)
  exact ⟨⟨x,P,deg,eq,rowIndependent ind x.J C P eq⟩⟩
end I4Dispersa
