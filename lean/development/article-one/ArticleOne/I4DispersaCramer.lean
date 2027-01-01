import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaSelected
import ArticleOne.I4BaseNormRing
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli I4Base.Norm MvPowerSeries Matrix
open scoped Classical
variable {S : Alphabet} {F ι R : Type} [Field F] [Fintype ι] [CommRing R]
  {m d : ℕ} {B : ι → MvPowerSeries S F}

def SectionBasis.mat (P : SectionBasis B m d) :=
  minor (sections m P.res (B ∘ P.src)) P.row

theorem SectionBasis.solve (P : SectionBasis B m d) (i : ι) :
    P.mat *ᵥ P.J i = fun j => coeff (P.row j) (B i) := by
  ext j
  have e := congrFun (P.matchRows i)
    (⟨P.row j,(memBand _).mpr (P.rangeRow j)⟩ : band S (cost S m d))
  simpa [mat,minor,Matrix.mulVec,dotProduct,Finset.sum_apply,testcol,mul_comm] using e

theorem SectionBasis.cramer (P : SectionBasis B m d) (i : ι) (j : Fin P.R) :
    P.mat.det * P.J i j =
      (P.mat.updateCol j (fun l => coeff (P.row l) (B i))).det := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← P.solve i,
    Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem integralData (f : R →+* F) (D : MvPolynomial S R)
    (hd : D.coeff 0 = 1) (N : ι → MvPolynomial S R)
    (eq : ∀ i, (MvPolynomial.map f D : MvPowerSeries S F)*B i = MvPolynomial.map f (N i)) :
    ∃ C : ι → MvPowerSeries S R,
      (∀ i, (D : MvPowerSeries S R)*C i = N i) ∧ (∀ i, MvPowerSeries.map f (C i) = B i) ∧
      ∀ (m d : ℕ) (P : SectionBasis B m d),
        (minor (sections m P.res (C ∘ P.src)) P.row).det ≠ 0 ∧
        f (minor (sections m P.res (C ∘ P.src)) P.row).det = P.mat.det := by
  obtain ⟨C,h⟩ := integralSeries f D hd N B eq
  have link := fun i => (h i).2
  exact ⟨C,fun i => (h i).1,link,fun _ _ P =>
    ⟨P.integralMinor f C link,minorMap f C link P⟩⟩
end I4Dispersa
