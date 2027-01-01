import ArticleOne.I4ContactoAngleFaceAvailable
import ArticleOne.I4ContactoDimension
open ArticleI ArticleI.Manuscript Real Finset NumberField MvPolynomial
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem faceLocalHouseOfScore {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a))
    (score : ∀ d : ℕ, 0 < d → ScoreSamplingPrinciple d) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C₁*h*exp (C₂*(log (log h))^exponent))) ≤
        ‖eval₂Hom φ (values51 φ α f) P‖ := by
  have p := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr nz)
  have r := neg_pos.mpr (log_neg p lt)
  obtain ⟨s,t⟩ := Effective.transfer51 hs sol li φ r (by rw [neg_neg,exp_log p])
    (hasValues51 hs sol φ lt) a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext u
  let e : ℝ := Module.finrank ℚ L
  let ρ := -log ‖φ α‖/(4*(e+1))
  have pe : 0 ≤ e := Nat.cast_nonneg _
  have pr : 0 < ρ := div_pos r (by positivity)
  have gap : e*ρ < -log ‖φ α‖/2 := by
    unfold ρ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A,pa,b⟩ := t L sub η kind ext ρ pr.le gap
  let v := max u 1
  obtain ⟨d,dv,fit⟩ := Effective.chooseDegree I v
    (show 0 ≤ e*(A+2) by positivity) (show 0 < ρ*(1/16:ℝ) by positivity)
  have pd : 0 < d := zero_lt_one.trans_le ((le_max_right _ _).trans dv)
  obtain ⟨J,g⟩ := b d
  obtain ⟨k,C,pk,CC,M₀,h⟩ := g J le_rfl v dv (1/16) fit
  obtain ⟨B,start,pB,w⟩ := faceAvailableOfScore hs sol arith base distinct pos primitive hp hq ne pc a cover
    d J M₀ (score d pd)
  have w' (m : ℕ) (hm : start ≤ m) :
      ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+(B+1)*(log m)^exponent := by
    obtain ⟨H,ha,pH,lo,hi⟩ := w m hm
    exact ⟨H,ha,pH,lo,hi.trans (by nlinarith [rpow_nonneg (log_natCast_nonneg m) exponent])⟩
  have lk := log_nonneg pk
  have kp : 0 < k := by linarith
  have pexp : 0 ≤ exponent := by unfold exponent; have h := betaPos; positivity
  refine ⟨C*k*exp 1,(B+1)*2^exponent,exp (log k+start+3),by positivity,by positivity,?_⟩
  intro P height ne deg big house
  have hp := (exp_pos _).trans_le big
  have l := (le_log_iff_exp_le hp).mpr big
  have l' : log 2 ≤ log (log height) :=
    log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) start])
  have th : start ≤ ⌈log (k*height)⌉₊ := by
    rw [log_mul kp.ne' hp.ne']
    exact_mod_cast (show (start:ℝ) ≤ (⌈log k + log height⌉₊:ℝ) from
      le_trans (by linarith : (start:ℝ) ≤ log k+log height) (Nat.le_ceil _))
  exact h.local51 pk CC (by positivity) pexp w' P ne (deg.trans (le_max_left _ _))
    house hp (by linarith : log k+1 ≤ log height) l' th

theorem faceLocalOfScore {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a))
    (score : ∀ d : ℕ, 0 < d → ScoreSamplingPrinciple d) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : MvPolynomial I ℤ,
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C₁*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤
        ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖ := by
  obtain ⟨s,result⟩ := faceLocalHouseOfScore hs sol li φ nz lt arith base distinct pos primitive hp hq ne pc a cover score
  refine ⟨s,?_⟩
  intro L inst sub η kind ext u
  obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := result L sub η kind ext u
  refine ⟨C₁,C₂,h₀,p₁,p₂,fun P nz deg big => ?_⟩
  have inj := MvPolynomial.map_injective (σ := I) (Int.castRingHom K) (by exact Int.cast_injective)
  have ne : MvPolynomial.map (Int.castRingHom K) P ≠ 0 := by
    intro h
    exact nz (inj (h.trans (map_zero _).symm))
  have de : (MvPolynomial.map (Int.castRingHom K) P).totalDegree ≤ u :=
    le_trans (Finset.sup_mono (support_map_subset _ _)) deg
  have h := bound _ _ ne de big (house51 L P)
  rw [eval₂Hom_map_hom,Subsingleton.elim (φ.comp (Int.castRingHom K)) (Int.castRingHom F)] at h
  exact h
