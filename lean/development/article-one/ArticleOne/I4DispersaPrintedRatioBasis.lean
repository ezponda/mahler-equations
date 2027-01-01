import ArticleOne.I4DispersaPrintedRatio
import ArticleOne.I4BaseContact

noncomputable section
namespace I4Dispersa
open ArticleI Finset Filter Real MvPowerSeries
open I4Base.Moduli I4Base.Norm I4Base.Reduction
open scoped Classical

variable {S : Alphabet} {F ι R k : Type} [Field k] [CommRing R]

/-- Membership of the support used for counting is exactly the Taylor
    window and the nonvanishing of the reduced coefficient vector. -/
theorem memPrintedOmega (hs : PrimeSet S) (B : ι → MvPowerSeries S R)
    (red : R →+* k) (U L : ℝ) (lin : (ι → k) →ₗ[k] k) (i : Fin (⌊exp L⌋₊+1)) :
    i ∈ omegaSet (fun j => MvPowerSeries.map red (B j)) U lin (⌊exp L⌋₊+1) ↔
      Smooth S i.val ∧ U ≤ log i.val ∧ log i.val ≤ L ∧
        lin (fun j => red (cut B U i.val j)) ≠ 0 := by
  rw [cut_map B U i.val red]
  let C := fun j => MvPowerSeries.map red (B j)
  constructor
  · intro h
    have nonzero : lin (cut C U i.val) ≠ 0 := (mem_filter.mp h).2
    have ex : ∃ a : S →₀ ℕ, index S a = i.val ∧ U ≤ weight (primes S) a := by
      by_contra hn
      exact nonzero (by rw [show cut C U i.val = 0 by simp [cut,hn],map_zero])
    obtain ⟨a,e,ha⟩ := ex
    have pos : 0 < i.val := e ▸ indexPos hs a
    refine ⟨⟨a,e.symm⟩,?_,((cutoffFloor L) i.val pos).mp i.isLt,nonzero⟩
    rw [← e,logIndex hs]
    exact ha
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,h.2.2.2⟩

section Residue
variable [Field F] [Fintype ι]
variable {m d p₀ H p a : ℕ} {M e δ η : ℝ} {B : ι → MvPowerSeries S F}

/-- The assertion for the rows of the specified basis and the specified
    residue field. There is no choice of field or minor in this definition. -/
def SectionBasis.PrintedRatioAt (P : SectionBasis B m d)
    (C : ι → MvPowerSeries S (Away F a))
    (place : Residual F a p (minor (sections m P.res (C ∘ P.src)) P.row).det)
    (H : ℕ) (δ η : ℝ) : Prop :=
  let _ : Field place.k := place.field
  PrintedRatio (fun i => MvPowerSeries.map place.red (sections m P.res (C ∘ P.src) i)) H m δ η

/-- Descend the same section denominator and the same row minor as
    `SectionBasis.fromResidual`, using the ratio in place of contact. -/
theorem SectionBasis.printedRatioAtResidual (P : SectionBasis B m d)
    (g : I4Base.Moduli.Good S p₀ M e m) (hp : p.Prime)
    (C : ι → MvPowerSeries S (Away F a))
    (D : MvPolynomial S (Away F a)) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (h : ∀ i, ∃ N : MvPolynomial S (Away F a), N.totalDegree ≤ d ∧
      (D : MvPowerSeries S (Away F a))*C i = N)
    (place : Residual F a p (minor (sections m P.res (C ∘ P.src)) P.row).det)
    (ratio : ∀ {k J : Type} [Field k] [ExpChar k p] {G : J → MvPowerSeries S k},
      Reduced G (cost S m d) → PrintedRatio G H m δ η) :
    P.PrintedRatioAt C place H δ η := by
  let _ : Field place.k := place.field
  let _ : CharP place.k p := place.char
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (period m) := ⟨g.period_pos.ne'⟩
  obtain ⟨_,pow,one,db,fixed,num⟩ := I4Base.Norm.atScale g D hd dd C h
  obtain ⟨r⟩ := reduceSections place.red m (period m) pow P.res (C ∘ P.src)
    (den (period m) D) one db fixed (fun j => num (P.src j))
    (testMinor place.red _ P.row (fun i => (P.rangeRow i).1) place.nz)
  exact ratio r

end Residue
end I4Dispersa

namespace I4Base.Reduction
open ArticleI I4Dispersa I4Base.Moduli Finset Filter Real MvPowerSeries
open scoped Classical

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
  {S : Alphabet} {B : ι → MvPowerSeries S K} {p₀ : ℕ} {A X M δ : ℝ} {C : ℕ}

/-- Contact uses some available basis and residue field. The quantitative
    estimate is eventually uniform over *all* such choices at that same
    modulus and prime, so an accuracy parameter never reselects the data. -/
def Model.ContactAndPrintedRatio (w : Model B) (s : Scheme S p₀) (δ : ℝ) : Prop :=
  ∀ q : ℕ → ℕ, Subpower s.m q →
    ∃ p : ℕ → ℕ, Subpower s.m p ∧
      (∀ᶠ H in atTop, (p H).Prime ∧ q H < p H ∧ ¬ p H ∣ w.a ∧
        ∃ P : SectionBasis B (s.m H) w.d, Holds P H (q H) δ ∧
          Nonempty (Residual K w.a (p H)
            (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det)) ∧
      ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ H : ℕ, m₀ ≤ s.m H → (p H).Prime →
        ∀ (P : SectionBasis B (s.m H) w.d)
          (place : Residual K w.a (p H)
            (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det),
          P.PrintedRatioAt w.C place H δ η

/-- Integrate the uniform estimate with the existing prime selection and
    contact on a prescribed `Scheme`. -/
theorem Model.contactAndPrintedRatioOnScheme (w : Model B) (s : Scheme S p₀)
    (hs : PrimeSet S) (logs : LinearLogs S A X) (ha : 0 ≤ A) (hc : 2*A ≤ C)
    (hM : 0 ≤ M) (mp : ∀ i, log (primes S i) ≤ M) (hd : 0 < δ)
    (small : δ*((C : ℝ)+2) ≤ 1/5) (ind : IndependentClasses B) :
    w.ContactAndPrintedRatio s δ := by
  let b := fun H => cost S (s.m H) w.d
  have db : Subpower s.m b := s.costSmall w.d
  have bas : ∀ᶠ H in atTop, Nonempty (SectionBasis B (s.m H) w.d) := by
    filter_upwards [s.good 1 one_pos] with H g
    exact basisAt g w.E w.he w.de B ind w.orig
  intro q dq
  obtain ⟨p,sp,r⟩ := onBasis s dq w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2) (into K w.ha) w.link bas
  refine ⟨p,sp,?_,?_⟩
  · filter_upwards [s.good 1 one_pos,s.ready hs logs ha hc M hd b p db sp,r]
      with H g ready h
    obtain ⟨pr,lt,avoid,P,⟨place⟩⟩ := h
    have ct : ContactFor S H (s.m H) (cost S (s.m H) w.d) (p H) δ :=
      ready.contact hs hd.le (by push_cast; linarith) hM mp
    refine ⟨pr,lt,avoid,P,?_,⟨place⟩⟩
    intro τ I inst
    exact P.fromResidual g ct w.C w.D w.hd w.dd w.num (q H) pr lt τ w.ha (w.mapComplex τ) place
  · intro η hη
    have eventual : ∀ᶠ H in atTop, (p H).Prime →
        ∀ (P : SectionBasis B (s.m H) w.d)
          (place : Residual K w.a (p H)
            (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det),
          P.PrintedRatioAt w.C place H δ η := by
      filter_upwards [s.good 1 one_pos,
        s.eventualPrintedRatio hs logs ha hc hM mp hd small b p db sp η hη] with H g rr
      intro hp P place
      exact P.printedRatioAtResidual g hp w.C w.D w.hd w.dd w.num place
        (fun r => rr hp r)
    obtain ⟨H₀,he⟩ := eventually_atTop.mp eventual
    refine ⟨(Finset.range H₀).sup s.m + 1,fun H large => he H ?_⟩
    by_contra! h
    have le : s.m H ≤ (Finset.range H₀).sup s.m := le_sup (mem_range.mpr h)
    omega

/-- Same exponent and modulus construction as `sparseOrder`, with the
    quantitative ratio kept for the actual reduction of the chosen basis. -/
theorem Model.contactAndPrintedRatio (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime)
    (out : p₀ ∉ S) (logs : LogInput S) (ind : IndependentClasses B) :
    ∃ δ > 0, ∃ s : Scheme S p₀, w.ContactAndPrintedRatio s δ := by
  obtain ⟨A,X,ha,hl⟩ := logs
  let C := ⌈2*A⌉₊
  let δ : ℝ := (1/10)/((C : ℝ)+2)
  have dp : 0 < δ := by unfold δ; positivity
  have small : δ*((C : ℝ)+2) ≤ 1/5 := by
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num
  obtain ⟨M,hm⟩ := (Set.finite_range (fun i : S => log (primes S i))).bddAbove
  obtain ⟨s⟩ := scheme hs hp out
  exact ⟨δ,dp,s,w.contactAndPrintedRatioOnScheme s hs hl ha (Nat.le_ceil _)
    (le_max_left 0 M) (fun i => (hm ⟨i,rfl⟩).trans (le_max_right _ M)) dp small ind⟩

end I4Base.Reduction
