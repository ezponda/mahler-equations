import ArticleOne.I4BaseNormRotations
import ArticleOne.I4BaseModel
import ArticleOne.I4DispersaSelected

noncomputable section

namespace I4Base.Norm

open ArticleI I4Dispersa Moduli
open scoped Classical

variable {σ R : Type} [DecidableEq σ] [Fintype σ] [CommRing R]

private theorem den_of_subsingleton (b : ℕ) [NeZero b] [Subsingleton (σ → ZMod b)]
    (D : MvPolynomial σ R) : den b D = D := by
  classical
  rw [den, Matrix.det_eq_elem_of_subsingleton _ 0]
  have h := rowSum (modExp σ b) D 0
  rw [Finset.sum_eq_single 0] at h
  · exact h
  · intro j _ ne
    exact (ne (Subsingleton.elim _ _)).elim
  · simp

theorem den_emptyAlphabet [IsEmpty σ] (b : ℕ) [NeZero b] (D : MvPolynomial σ R) :
    den b D = D :=
  den_of_subsingleton b D

theorem den_period_one (D : MvPolynomial σ R) : den 1 D = D :=
  den_of_subsingleton 1 D

theorem rootProduct_emptyAlphabet [IsEmpty σ] (b : ℕ) [NeZero b] (D : MvPolynomial σ ℂ) :
    rootProduct (b := b) D = D := by
  rw [← den_eq_rootProduct, den_emptyAlphabet]

theorem rootProduct_period_one (D : MvPolynomial σ ℂ) : rootProduct (b := 1) D = D := by
  rw [← den_eq_rootProduct, den_period_one]

omit [DecidableEq σ] [Fintype σ] in
private theorem mapPolynomialToSeries {T : Type} [CommRing T] (f : R →+* T)
    (D : MvPolynomial σ R) :
    MvPowerSeries.map f (D : MvPowerSeries σ R) = (MvPolynomial.map f D : MvPowerSeries σ T) := by
  apply MvPowerSeries.ext
  intro a
  simp [MvPolynomial.coeff_coe, MvPowerSeries.coeff_map, MvPolynomial.coeff_map]

omit [DecidableEq σ] [Fintype σ] in
private theorem mapDegree {T : Type} [CommRing T] (f : R →+* T) (D : MvPolynomial σ R) :
    (MvPolynomial.map f D).totalDegree ≤ D.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f D)

variable {S : Alphabet} {p m d : ℕ} {M ε : ℝ} {ι : Type}

/-- The same denominator used in `atScale` and its rotation product in the chosen embedding. -/
theorem atScale_with_product (g : Good S p M ε m) [NeZero (period m)] (f : R →+* ℂ)
    (D : MvPolynomial S R) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (B : ι → MvPowerSeries S R)
    (h : ∀ i, ∃ N : MvPolynomial S R, N.totalDegree ≤ d ∧ (D : MvPowerSeries S R)*B i = N) :
    let b := period m
    let E := den b D
    let c := costBound S b d
    let P := rootProduct (b := b) (MvPolynomial.map f D)
    MvPolynomial.map f E = P ∧ P.coeff 0 = 1 ∧ P.totalDegree ≤ c ∧
    (∀ a, P.coeff a ≠ 0 → ∀ i, b ∣ a i) ∧
    1 ≤ c ∧ (∀ i : S, (i.val : ZMod m)^b = 1) ∧
    E.coeff 0 = 1 ∧ E.totalDegree ≤ c ∧
    (∀ a, E.coeff a ≠ 0 → ∀ i, b ∣ a i) ∧
    ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ c ∧ (E : MvPowerSeries S R)*B i = A := by
  dsimp only
  have eq := mapDen_eq_rootProduct (b := period m) f D
  have scaleBounds := atScale g D hd dd B h
  refine ⟨eq, ?_, ?_, ?_, scaleBounds⟩
  all_goals obtain ⟨_, _, one, degree, support, _⟩ := scaleBounds
  · rw [← eq, MvPolynomial.coeff_map, one, map_one]
  · rw [← eq]
    exact (mapDegree _ _).trans degree
  · intro a ha
    rw [← eq, MvPolynomial.coeff_map] at ha
    exact support a fun z => ha (by rw [z, map_zero])

/-- The original residue numerator and its evaluation after changing coefficients. -/
theorem sectionNum_with_product (g : Good S p M ε m) [NeZero (period m)] (f : R →+* ℂ)
    (D N : MvPolynomial S R) (dd : D.totalDegree ≤ d) (dn : N.totalDegree ≤ d)
    (B : MvPowerSeries S R) (eq : (D : MvPowerSeries S R)*B = N) (r : ZMod m) :
    let b := period m
    let χ := fun a => (index S a : ZMod m)
    let A := slice χ r (num b D N)
    let P := rootProduct (b := b) (MvPolynomial.map f D)
    A.totalDegree ≤ b^S.card*d ∧
    (MvPolynomial.map f A).totalDegree ≤ b^S.card*d ∧
    (den b D : MvPowerSeries S R)*part χ r B = A ∧
    (P : MvPowerSeries S ℂ)*part χ r (MvPowerSeries.map f B) = MvPolynomial.map f A ∧
    MvPolynomial.map f A = slice χ r (num b (MvPolynomial.map f D) (MvPolynomial.map f N)) := by
  dsimp only
  obtain ⟨degree, identity⟩ := sectionNum g D N dd dn B eq r
  refine ⟨degree, (mapDegree f _).trans degree, identity, ?_, ?_⟩
  · have mapPart : MvPowerSeries.map f (part (fun a => (index S a : ZMod m)) r B) =
        part (fun a => (index S a : ZMod m)) r (MvPowerSeries.map f B) := by
      apply MvPowerSeries.ext
      intro a
      rw [MvPowerSeries.coeff_map]
      change f (if (index S a : ZMod m) = r then MvPowerSeries.coeff a B else 0) =
        if (index S a : ZMod m) = r then MvPowerSeries.coeff a (MvPowerSeries.map f B) else 0
      rw [MvPowerSeries.coeff_map]
      split <;> simp
    have h := congrArg (MvPowerSeries.map f) identity
    rwa [map_mul, mapPolynomialToSeries, mapPolynomialToSeries, mapDen_eq_rootProduct, mapPart] at h
  · rw [mapSlice, mapNum]

theorem rootProduct_factorization {F : Type} [Field F] {b : ℕ} [NeZero b] [NeZero (b : F)]
    [HasEnoughRootsOfUnity F b] (D N : MvPolynomial σ F) :
    rootProduct (b := b) D = D * num b D 1 ∧ num b D N = N * num b D 1 := by
  rw [← den_eq_rootProduct]
  exact ⟨divisible _ D, numerator _ D N⟩

end I4Base.Norm

namespace I4Base.Reduction

open ArticleI I4Dispersa Moduli I4Base.Norm
open scoped Classical

variable {F J : Type} [Field F] [NumberField F] [Fintype J] {S : Alphabet}
  {p m : ℕ} {M ε : ℝ} {B : J → MvPowerSeries S F}

/-- The product formula on the same integral sections passed to `SectionBasis.fromResidual`. -/
theorem Model.selectedSections_rootProduct (w : Model B) (g : Good S p M ε m)
    (P : SectionBasis B m w.d) (τ : F →+* ℂ) :
    letI : NeZero (period m) := ⟨g.period_pos.ne'⟩
    let f := complex τ w.ha
    let E := den (period m) w.D
    let E' := rootProduct (b := period m) (MvPolynomial.map f w.D)
    MvPolynomial.map f E = E' ∧
    ∀ j : Fin P.R, ∃ A : MvPolynomial S (Away F w.a), A.totalDegree ≤ cost S m w.d ∧
      (E : MvPowerSeries S (Away F w.a)) * sections m P.res (w.C ∘ P.src) j = A ∧
      (E' : MvPowerSeries S ℂ) * sections m P.res ((fun i => MvPowerSeries.map τ (B i)) ∘ P.src) j =
        MvPolynomial.map f A := by
  let _ : NeZero (period m) := ⟨g.period_pos.ne'⟩
  dsimp only
  refine ⟨mapDen_eq_rootProduct _ _, fun j => ?_⟩
  obtain ⟨N, dn, e⟩ := w.num (P.src j)
  obtain ⟨degree, _, identity, mapped, _⟩ := sectionNum_with_product g (complex τ w.ha) w.D N
    w.dd dn _ e (P.res j)
  refine ⟨_, degree.trans (Nat.mul_le_mul_left _ (le_max_right 1 _)), identity, ?_⟩
  rw [w.mapComplex τ] at mapped
  exact mapped

end I4Base.Reduction
