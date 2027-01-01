import ArticleOne.I4BaseNormSections
noncomputable section
namespace I4Base.Norm
open ArticleI Moduli Filter
open scoped Classical
variable {S : Alphabet} {p : ℕ} {R ι : Type} [CommRing R]

theorem forContact [Fintype ι] (hs : PrimeSet S) (hp : p.Prime) (out : p ∉ S)
    (D : MvPolynomial S R) (hd : D.coeff 0 = 1)
    (B : ι → MvPowerSeries S R)
    (h : ∀ i, ∃ N : MvPolynomial S R, (D : MvPowerSeries S R)*B i = N) :
    ∃ f : ℝ → ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop,
      let m := f X
      Good S p X (δ/8) m ∧
      (∀ i : S, (i.val : ZMod m)^period m = 1) ∧
      ∃ (c : ℕ) (E : MvPolynomial S R), 1 ≤ c ∧ (c:ℝ) ≤ (m:ℝ)^(δ/8) ∧
        E.coeff 0 = 1 ∧ E.totalDegree ≤ c ∧
        (∀ a, E.coeff a ≠ 0 → ∀ i, period m ∣ a i) ∧
        ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ c ∧
          (E : MvPowerSeries S R)*B i = A := by
  choose N e using h
  let d := max D.totalDegree (Finset.univ.sup fun i => (N i).totalDegree)
  have dn (i) : (N i).totalDegree ≤ d :=
    (Finset.le_sup (f := fun i => (N i).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨f,t⟩ := scale hs hp out d
  refine ⟨f,fun δ hδ => ?_⟩
  filter_upwards [t δ hδ] with X a
  letI : NeZero (period (f X)) := ⟨a.1.period_pos.ne'⟩
  obtain ⟨u,v,w⟩ := atScale a.1 D hd (show D.totalDegree ≤ d from le_max_left _ _) B
    (fun i => ⟨N i,dn i,e i⟩)
  exact ⟨a.1,v,_,den (period (f X)) D,u,a.2,w⟩
end I4Base.Norm
