import ArticleOne.I4BaseSpread
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}

structure Model (B : J → MvPowerSeries S K) where
  a : ℕ
  ha : 0 < a
  d : ℕ
  D : MvPolynomial S (Away K a)
  hd : D.coeff 0 = 1
  dd : D.totalDegree ≤ d
  C : J → MvPowerSeries S (Away K a)
  link : ∀ i, MvPowerSeries.map (into K ha) (C i) = B i
  num : ∀ i, ∃ N : MvPolynomial S (Away K a), N.totalDegree ≤ d ∧
    (D : MvPowerSeries S (Away K a))*C i = N
  E : MvPolynomial S K
  he : E.coeff 0 = 1
  de : E.totalDegree ≤ d
  orig : ∀ i, ∃ N : MvPolynomial S K, N.totalDegree ≤ d ∧ (E : MvPowerSeries S K)*B i = N

theorem model (D : MvPolynomial S K) (hd : D.coeff 0 = 1)
    (B : J → MvPowerSeries S K)
    (h : ∀ i, ∃ N : MvPolynomial S K, (D : MvPowerSeries S K)*B i = N) :
    Nonempty (Model B) := by
  choose N e using h
  let s := D.support.image (fun t => D.coeff t) ∪
    univ.biUnion (fun i => (N i).support.image (fun t => (N i).coeff t))
  obtain ⟨a,ha,w⟩ := spread s
  obtain ⟨A,u⟩ := liftPoly D ha (fun _ t => w _ (mem_union_left _ (mem_image_of_mem _ t)))
  choose P v using fun i => liftPoly (N i) ha (fun _ t => w _ (mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ t⟩)))
  have one : A.coeff 0 = 1 := by
    let τ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    apply faithful τ ha
    rw [← compatible,RingHom.comp_apply,← MvPolynomial.coeff_map,u,hd,map_one,map_one]
  obtain ⟨C,c,l,_⟩ := integralData (B := B) (into K ha) A one P
    (fun i => by rw [u,v,e])
  let f := fun i => max (N i).totalDegree (P i).totalDegree
  let d := max (max A.totalDegree D.totalDegree) (univ.sup f)
  have bd (i) : f i ≤ d := (le_sup (f := f) (mem_univ i)).trans (le_max_right _ _)
  exact ⟨⟨a,ha,d,A,one,(le_max_left _ _).trans (le_max_left _ _),C,l,
    fun i => ⟨P i,(le_max_right _ _).trans (bd i),c i⟩,
    D,hd,(le_max_right _ _).trans (le_max_left _ _),
    fun i => ⟨N i,(le_max_left _ _).trans (bd i),e i⟩⟩⟩

theorem Model.mapComplex {B : J → MvPowerSeries S K} (w : Model B) (τ : K →+* ℂ) (i : J) :
    MvPowerSeries.map (complex τ w.ha) (w.C i) = MvPowerSeries.map τ (B i) := by
  rw [← compatible,← w.link i]
  ext t
  simp [coeff_map]
end I4Base.Reduction
