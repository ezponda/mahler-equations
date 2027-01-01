import ArticleOne.I4BaseNormScale
import ArticleOne.I4DispersaReduced
noncomputable section
namespace I4Base.Norm
open ArticleI Moduli I4Dispersa
open scoped Classical
variable {S : Alphabet} {p m d : ℕ} {M ε : ℝ} {R ι : Type} [CommRing R]

theorem atScale (g : Good S p M ε m) [NeZero (period m)]
    (D : MvPolynomial S R) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (B : ι → MvPowerSeries S R)
    (h : ∀ i, ∃ N : MvPolynomial S R, N.totalDegree ≤ d ∧ (D : MvPowerSeries S R)*B i = N) :
    let E := den (period m) D
    let c := costBound S (period m) d
    1 ≤ c ∧ (∀ i : S, (i.val : ZMod m)^period m = 1) ∧
    E.coeff 0 = 1 ∧ E.totalDegree ≤ c ∧
    (∀ a, E.coeff a ≠ 0 → ∀ i, period m ∣ a i) ∧
    ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ c ∧
      (E : MvPowerSeries S R)*B i = A := by
  refine ⟨costPos S g.period_pos d,g.pow,?_⟩
  have t := common (period m) D hd (dd.trans (le_max_right 1 d)) B (by
    intro i
    obtain ⟨N,l,e⟩ := h i
    exact ⟨N,l.trans (le_max_right _ _),e⟩)
  simpa only [Fintype.card_coe,costBound] using t

theorem sectionNum (g : Good S p M ε m) [NeZero (period m)]
    (D N : MvPolynomial S R) (dd : D.totalDegree ≤ d) (dn : N.totalDegree ≤ d)
    (B : MvPowerSeries S R) (e : (D : MvPowerSeries S R)*B = N) (r : ZMod m) :
    let χ := fun a => (index S a : ZMod m)
    let A := slice χ r (num (period m) D N)
    A.totalDegree ≤ (period m)^S.card*d ∧
    (den (period m) D : MvPowerSeries S R)*part χ r B = A := by
  dsimp only
  constructor
  · apply (sliceDeg _ _ _).trans
    have t := (bounds (modExp S (period m)) dd dn).2
    rw [Fintype.card_fun,ZMod.card,Fintype.card_coe] at t
    exact t
  · rw [residue m (period m) g.pow r _ B (by
      intro a t
      rw [MvPolynomial.coeff_coe] at t
      exact fixed _ _ a t),clears _ D N B e]
    apply MvPowerSeries.ext
    intro a
    rw [MvPolynomial.coeff_coe,sliceCoeff]
    rw [← MvPolynomial.coeff_coe]
    rfl

end I4Base.Norm
