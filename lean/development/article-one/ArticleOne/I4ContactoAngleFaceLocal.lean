import ArticleOne.I4ContactoAngleFaceLocalCore
import ArticleOne.I4ContactoAngleScoreComplete
import ArticleOne.I4ContactoAngleNormalizeRays
open ArticleI ArticleI.Manuscript Real Finset NumberField MvPolynomial
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem normalizeFaceSupport {S : Alphabet} {ι : Type} [Fintype ι] (hs : PrimeSet S)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i)) {p q U : ℕ} {c loss : ℝ}
    {allow : ℕ → Prop} (cover : FaceSupport base p q c loss U allow) :
    ∃ B : Finset (Expn S),
      (∀ i ∈ B, 1 < index S i) ∧ (∀ i ∈ B, PrimitiveRay i) ∧
        FaceSupport (fun i : ↥B => i.val) p q c loss U allow := by
  choose b e pe pr pb power using fun i => primitiveBasePower hs (base i) (pos i)
  let B := univ.image b
  refine ⟨B,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact pb i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact pr i
  · intro t h
    rcases cover t h with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · obtain ⟨i,u,k,pu,le,eq⟩ := a
      exact Or.inr (Or.inr ⟨⟨b i,mem_image_of_mem b (mem_univ i)⟩,u,e i*k,pu,le,
        eq.trans (congrArg (u*·) (power i k))⟩)

theorem faceLocal {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : MvPolynomial I ℤ,
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C₁*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤
        ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖ := by
  obtain ⟨B,pB,primitive,support⟩ := normalizeFaceSupport hs base pos cover
  exact faceLocalOfScore hs sol li φ nz lt arith (fun i : ↥B => i.val)
    Subtype.val_injective (fun i => pB i i.property) (fun i => primitive i i.property)
    hp hq ne pc a support (fun _ d => scoreSamplingPrinciple d)

theorem faceLocalHouse {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C₁*h*exp (C₂*(log (log h))^exponent))) ≤
        ‖eval₂Hom φ (values51 φ α f) P‖ := by
  obtain ⟨B,pB,primitive,support⟩ := normalizeFaceSupport hs base pos cover
  exact faceLocalHouseOfScore hs sol li φ nz lt arith (fun i : ↥B => i.val)
    Subtype.val_injective (fun i => pB i i.property) (fun i => primitive i i.property)
    hp hq ne pc a support (fun _ d => scoreSamplingPrinciple d)
