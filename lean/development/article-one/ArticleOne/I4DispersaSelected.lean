import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaSameScheme
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli I4Base.Norm MvPowerSeries
open scoped Classical
variable {S : Alphabet} {F ι R : Type} [Field F] [Fintype ι] [CommRing R]
  {m d p₀ H p : ℕ} {M ε δ : ℝ} {B : ι → MvPowerSeries S F}

theorem minorMap (f : R →+* F) (C : ι → MvPowerSeries S R)
    (link : ∀ i, MvPowerSeries.map f (C i) = B i) (P : SectionBasis B m d) :
    f (minor (sections m P.res (C ∘ P.src)) P.row).det =
      (minor (sections m P.res (B ∘ P.src)) P.row).det := by
  rw [f.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  change f (if (index S (P.row i) : ZMod m) = P.res j then coeff (P.row i) (C (P.src j)) else 0) =
    if (index S (P.row i) : ZMod m) = P.res j then coeff (P.row i) (B (P.src j)) else 0
  rw [← link,coeff_map]
  split <;> simp

theorem SectionBasis.integralMinor (P : SectionBasis B m d) (f : R →+* F)
    (C : ι → MvPowerSeries S R) (link : ∀ i, MvPowerSeries.map f (C i) = B i) :
    (minor (sections m P.res (C ∘ P.src)) P.row).det ≠ 0 := by
  intro eq
  apply P.det
  rw [← minorMap f C link P,eq,map_zero]

theorem SectionBasis.contact {k I : Type} [Field k] [CharP k p] [ExpChar k p] [Fintype I]
    (P : SectionBasis B m d) (g : I4Base.Moduli.Good S p₀ M ε m)
    (contact : ContactFor S H m (cost S m d) p δ)
    (C : ι → MvPowerSeries S R)
    (D : MvPolynomial S R) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (h : ∀ i, ∃ N : MvPolynomial S R, N.totalDegree ≤ d ∧ (D : MvPowerSeries S R)*C i = N)
    (q : ℕ) (hp : p.Prime) (lt : q < p)
    (red : R →+* k) (onto : Function.Surjective red) (emb : R →+* ℂ) (faith : Function.Injective emb)
    (nz : red (minor (sections m P.res (C ∘ P.src)) P.row).det ≠ 0)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ q)
    (z : I → ℂ) (hz : z ≠ 0) :
    ∃ i ≤ ⌊Real.exp (upperCut H m δ)⌋₊/2, PowerSeries.coeff i
      (auxiliary (genuine (sections m P.res (C ∘ P.src)) (lowerCut H m) emb) t e z) ≠ 0 := by
  letI : NeZero (period m) := ⟨g.period_pos.ne'⟩
  obtain ⟨_,_,one,db,fixed,num⟩ := atScale g D hd dd C h
  exact contact q hp lt red onto emb faith P.res (C ∘ P.src) (den (period m) D)
    one db fixed (fun j => num (P.src j)) P.row (fun j => (P.rangeRow j).1) nz t e inj bounds z hz
end I4Dispersa
