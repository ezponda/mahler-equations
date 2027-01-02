import CandidateI.InfinitePrimes.Reserve
import CandidateI.InfinitePrimes.Counts

/-! Countability is needed for polynomials and algebraic images, never for embeddings of K.
The transfer statement is local to one tuple of colours and one point. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open _root_.ArticleI Filter MvPolynomial
open scoped Classical Topology

variable {F : Type} [NormedField F] [CompleteSpace F] [CharZero F]

private theorem stableAt {z : F} (hz : ‖z‖ < 1) {n : ℕ} (b : Fin n → Bool)
    (Q : MvPolynomial (Fin n) ℚ) (A : Fin n → Finset ℕ) :
    ∃ y : ℕ, ∀ S : Fin n → Set ℕ, (∀ i p, p ≤ y → (p ∈ S i ↔ p ∈ A i)) →
      aeval (fun i => value z (b i) (A i)) Q ≠ 0 →
      aeval (fun i => value z (b i) (S i)) Q ≠ 0 := by
  by_contra! h
  choose S agree nz zero using h
  have t : Tendsto (fun y i => value z (b i) (S y i)) atTop
      (𝓝 (fun i => value z (b i) (A i))) :=
    tendsto_pi_nhds.mpr fun i => continuous_value hz _ _ (fun y => S y i) (fun y => agree y i)
  have cont : Continuous (fun x : Fin n → F => aeval x Q) := by
    simp only [aeval_def,eval₂_eq_eval_map]
    exact continuous_eval _
  have u := (cont.tendsto _).comp t
  have v : Tendsto (fun y => aeval (fun i => value z (b i) (S y i)) Q) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun y => (zero y).symm)
  exact nz 0 (tendsto_nhds_unique u v)

/-- Algebraic independence on all finite prime sets, for this colour pattern. -/
def FiniteCase (φ : K →+* F) (z : F) {n : ℕ} (b : Fin n → Bool) : Prop :=
  let _ := φ.toAlgebra
  ∀ A : Fin n → Finset ℕ, Valid b (fun i => (A i : Set ℕ)) →
    AlgebraicIndependent K (fun i => value z (b i) (A i))

/-- The extension from finite prime sets, for all colour patterns for which the premise holds. -/
def Transfer (P : Set ℕ) (φ : K →+* F) (z : F) : Prop :=
  let _ := φ.toAlgebra
  ∀ (n : ℕ) (b : Fin n → Bool), FiniteCase φ z b →
    ∀ S : Fin n → Set ℕ, Valid b S → (∀ i, (S i \ P).Finite) →
      AlgebraicIndependent K (fun i => value z (b i) (S i))

private abbrev Point (E : Type) [NormedField E] [CharZero E] :=
  {z : E // IsAlgebraic ℚ z ∧ ‖z‖ < 1}

private theorem points_countable (E : Type) [NormedField E] [CharZero E] :
    Countable (Point E) := by
  have : Countable {z : E // IsAlgebraic ℚ z} := Algebraic.countable ℚ E
  exact Function.Injective.countable
    (f := fun z : Point E => (⟨z.val,z.property.1⟩ : {z : E // IsAlgebraic ℚ z}))
    fun _ _ h => Subtype.ext (congrArg (fun x : {z : E // IsAlgebraic ℚ z} => x.val) h)

/-- One reserve for a countable array of ambient fields. -/
theorem simultaneous {Ω : Type} [Countable Ω] (E : Ω → Type)
    [∀ w, NormedField (E w)] [∀ w, CompleteSpace (E w)] [∀ w, CharZero (E w)] :
    ∃ P : Set ℕ, Large P ∧ ∀ (w : Ω) (φ : K →+* E w) (α : K), ‖φ α‖ < 1 →
      Transfer P φ (φ α) := by
  classical
  let : ∀ w, Countable (Point (E w)) := fun w => points_countable _
  let T := Σ w : Ω, Point (E w) × (Σ n : ℕ, (Fin n → Bool) × MvPolynomial (Fin n) ℚ)
  have : Countable T := by unfold T; infer_instance
  let arity : T → ℕ := fun t => t.2.2.1
  let test (t : T) (S : Fin (arity t) → Set ℕ) : Prop :=
    aeval (fun i => value t.2.1.val (t.2.2.2.1 i) (S i)) t.2.2.2.2 ≠ 0
  obtain ⟨H,grow,run⟩ := select arity test
    (fun t A => stableAt t.2.1.property.2 t.2.2.2.1 t.2.2.2.2 A)
  obtain ⟨P,large,gaps⟩ := reserve H (fun x => (grow x).2)
  refine ⟨P,large,fun w φ α hz => ?_⟩
  let z : Point (E w) := ⟨φ α,IsAlgebraic.algHom φ.toRatAlgHom
    (Algebra.IsAlgebraic.isAlgebraic α),hz⟩
  unfold Transfer
  intro _ n b base S valid almost
  let _ : Algebra K (E w) := φ.toAlgebra
  have tower : IsScalarTower ℚ K (E w) := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast φ q).symm
  apply AlgebraicIndependent.extendScalars (R := ℚ)
  refine algebraicIndependent_iff.mpr fun Q zero => ?_
  by_contra nz
  let t : T := ⟨w,z,n,b,Q⟩
  refine run t S ?_ (gaps n S almost) zero
  filter_upwards [eventually_valid valid] with x hx
  have ind := base (fun i => cut x (S i)) hx
  have rat := ind.restrictScalars (R := ℚ) (algebraMap ℚ K).injective
  exact fun e => nz (rat.eq_zero_of_aeval_eq_zero Q e)

omit [CompleteSpace F] [CharZero F] in
/-- Reassemble a family of arbitrary cardinality from ordered finite sublists. -/
theorem assemble {P : Set ℕ} {φ : K →+* F} {z : F} (tr : Transfer P φ z)
    {J : Type} (b : J → Bool) (S : J → Index P)
    (inj : Function.Injective fun j => (b j,S j))
    (base : ∀ (n : ℕ) (f : Fin n → J), FiniteCase φ z (b ∘ f)) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K (fun j => value z (b j) (S j).val) := by
  intro _
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  let := ht.fintype
  let e := Fintype.equivFin t
  let f : Fin (Fintype.card t) → J := fun i => (e.symm i).val
  have v : Valid (b ∘ f) (fun i => (S (f i)).val) := by
    refine ⟨fun i => (S (f i)).property.1,fun i j h => e.symm.injective (Subtype.ext ?_)⟩
    exact inj (Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
  have a := tr _ _ (base _ f) _ v (fun i => (S (f i)).property.2)
  simpa only [Function.comp_def,f,Equiv.symm_apply_apply] using a.comp e e.injective

end CandidateI.InfinitePrimes
