import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoAllPlaces
import ArticleOne.I4BaseJetFunctions
import ArticleOne.I4BaseOperators
import ArticleOne.I4BaseLiftArticle
import ArticleOne.I4DescensoMarkedEndpoint

noncomputable section
namespace I4Base
open ArticleI IntermediateField
open scoped ComplexConjugate Classical

def markedBeta (a : K) (e : ℕ) : ℂ := (embed a)⁻¹ ^ e

def printedMark (a : K) (e : ℕ) : Prop :=
  InDisc a ∧ 0 < e ∧ IsIntegral ℤ (markedBeta a e) ∧
  ∀ σ : ℚ⟮markedBeta a e⟯ →ₐ[ℚ] ℂ,
    let b : ℚ⟮markedBeta a e⟯ := ⟨_,mem_adjoin_simple_self ℚ _⟩
    σ b ≠ markedBeta a e → σ b ≠ conj (markedBeta a e) → ‖σ b‖ ≤ 1

theorem markedPoint_iff (a : K) (e : ℕ) :
    I4Descenso.MarkedPoint a e ↔ printedMark a e := by
  let T := I4Descenso.pointField a
  let x : T := I4Descenso.pointGenerator a
  let ι : T →+* ℂ := embed.comp (I4Descenso.pointInclusion a)
  let ψ : T →ₐ[ℚ] ℂ := { toRingHom := ι, commutes' := fun q => map_ratCast ι q }
  let β := (x⁻¹)^e
  have ha : ι x = embed a := rfl
  have hb : ψ β = markedBeta a e := by
    change ι ((x⁻¹)^e) = _
    rw [map_pow,map_inv₀,ha]
    rfl
  have hb₀ : ι ((x⁻¹)^e) = markedBeta a e := hb
  have im : (ℚ⟮β⟯ : IntermediateField ℚ T).map ψ = ℚ⟮markedBeta a e⟯ := by
    rw [IntermediateField.adjoin_map,Set.image_singleton,hb]
  let E : ℚ⟮β⟯ ≃ₐ[ℚ] ℚ⟮markedBeta a e⟯ :=
    (IntermediateField.equivMap _ ψ).trans (IntermediateField.equivOfEq im)
  have he : E (I4Descenso.Mark.reciprocal x e) =
      (⟨markedBeta a e,mem_adjoin_simple_self ℚ _⟩ : ℚ⟮markedBeta a e⟯) := Subtype.ext hb
  have eqInv : I4Descenso.Mark.reciprocal x e =
      E.symm (⟨markedBeta a e,mem_adjoin_simple_self ℚ _⟩ : ℚ⟮markedBeta a e⟯) :=
    E.injective (by rw [he,E.apply_symm_apply])
  change I4Descenso.Mark.Condition ι x e ↔ _
  constructor
  · intro h
    have inside : InDisc a :=
      ⟨(map_ne_zero embed).mp (norm_pos_iff.mp (ha ▸ h.inside.1)),ha ▸ h.inside.2⟩
    refine ⟨inside,h.exponent_pos,hb₀ ▸ (I4Descenso.Mark.integralAtInclusion ι _).mpr h.integral,fun σ h₁ h₂ => ?_⟩
    apply h.conjugates (σ.comp E.toAlgHom)
    · simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,he,hb₀] using h₁
    · simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,he,hb₀] using h₂
  · rintro ⟨inside,ep,integral,conjugates⟩
    refine I4Descenso.Mark.Condition.ofInclusion
      ⟨by rw [ha]; exact norm_pos_iff.mpr ((map_ne_zero embed).mpr inside.1),
       ha.symm ▸ inside.2⟩ ep (hb₀.symm ▸ integral) ?_
    intro σ h₁ h₂
    have bound := conjugates (σ.comp E.symm.toAlgHom)
      (by change σ (E.symm _) ≠ _; rw [← eqInv,← hb₀]; exact h₁)
      (by change σ (E.symm _) ≠ _; rw [← eqInv,← hb₀]; exact h₂)
    simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,← eqInv] using bound

theorem markedAtPoint [ExternalInput.Evertse] (a : K) (e : ℕ) (mark : printedMark a e) (S : Alphabet) :
    AtPoint S a := I4Descenso.markedSpecialization ((markedPoint_iff a e).mpr mark) S

theorem Operators.markedRank [ExternalInput.Evertse] {S : Alphabet} {L : Labels} {I : Type} [Fintype I]
    (hs : PrimeSet S) (A : I → L → ArticleI.RowRing S)
    (reg : ∀ i j, ArticleI.Manuscript.RegularOperator S (A i j)) {a : K} {e : ℕ}
    (mark : printedMark a e) :
    (∀ i, Converges (action hs (A i))) ∧ ∃ y : I → ℂ,
      Values (fun i => action hs (A i)) a y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
      RingHom.ker (MvPolynomial.aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span (valueGenerators A y) :=
  specialization hs A reg a (I4Base.markedAtPoint a e mark S)

def OpeningCases {I : Type} (f : I → Series) (a : K) : Prop :=
  (∃ S, PrimeSet S ∧ S.card ≤ 2 ∧ ∀ i, SolutionOn S (f i)) ∨
    (∃ b : ℕ, 2 ≤ b ∧ a = 1 / (b : K)) ∨
    (∀ i, ∃ S, PolynomialSolution S (f i))

/-- The basis, matrix and rational remainder work simultaneously in the
three opening cases and at every marked complex point. -/
theorem uniformLiftingAtOpeningOrMark [ExternalInput.Evertse] {I : Type} [Fintype I] (opening : OpeningTheorem)
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (OpeningCases f a ∨ ∃ e, printedMark a e) → B.LiftsAt a ha := by
  choose T hT using hf
  let S := Finset.univ.biUnion T
  have hs : PrimeSet S := unionPrime T (fun i => (hT i).1)
  have sol (i : I) : SolutionOn S (f i) := by
    obtain ⟨hp,z,P,nz,rhs⟩ := hT i
    have sub : T i ⊆ S := Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
    exact ⟨hs,z,_,widenNe sub nz,by rw [widenAction hp hs sub P z]; exact rhs⟩
  obtain ⟨J,inst,B,lift⟩ := uniformLiftingOfOpening opening f (fun i => ⟨S,sol i⟩)
  refine ⟨J,inst,B,fun a ha h => ?_⟩
  rcases h with casesA | ⟨e,mark⟩
  · exact lift a ha casesA
  · exact B.liftsAt ha ((markedAtPoint a e mark S) J (f ∘ B.a) (fun j => sol (B.a j)))

/-- Apply the uniform rational presentation to the weighted jets of the
Pascal box via the already established polynomial equations for the jets. -/
theorem weightedBoxLifting {S : Alphabet} (hs : PrimeSet S)
    {f : Series} (hf : PascalOn (S := S) Finset.univ f) (N : S → ℕ) (m r : ℕ)
    (a3 : A3) :
    ∃ (J : Type) (fin : Fintype J)
      (B : @Disc.Presentation K _ embed rational (Grid N × Fin m) (fullW N f r) J fin),
      ∀ a (ha : InDisc a), B.LiftsAt a ha := by
  let g : Grid N × Fin m → Series := fullW N f r
  have poly (i : Grid N × Fin m) : PolynomialSolution S (g i) :=
    purePolynomial hs (weightedPure hs hf i.1 i.2.val r)
  obtain ⟨J,inst,B,lift⟩ := uniformLifting g (fun i => converges (solution (poly i)))
  exact ⟨J,inst,B,fun a ha => lift a ha (a3 S hs a ha J (g ∘ B.a)
    (fun j => poly (B.a j))).1⟩

end I4Base
