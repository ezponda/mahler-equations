import CandidateI.InfinitePrimes.Finite
import CandidateI.Printed.Mark

/-! Selection across all algebraic points and their places. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open _root_.ArticleI I4Descenso NumberField CandidateI.Printed
open CandidateI.Principal
open scoped Classical IntermediateField

private theorem countable_K : Countable K := by
  let : Countable {z : ℂ // IsAlgebraic ℚ z} := Algebraic.countable ℚ ℂ
  exact Function.Injective.countable (f := fun α : K =>
    (⟨embed α, IsAlgebraic.algHom embed.toRatAlgHom
      (Algebra.IsAlgebraic.isAlgebraic α)⟩ : {z : ℂ // IsAlgebraic ℚ z}))
    fun _ _ h => embed.injective (congrArg (fun x : {z : ℂ // IsAlgebraic ℚ z} => x.val) h)

private theorem countable_places (E : Type) [Field E] [NumberField E] [Countable E] :
    Countable (Place E) := by
  let : Countable (𝓞 E) := Function.Injective.countable (f := fun x : 𝓞 E => (x : E))
    Subtype.val_injective
  let : Countable (Ideal (𝓞 E)) := Function.Surjective.countable
    (f := fun s : Finset (𝓞 E) => Ideal.span (s : Set (𝓞 E)))
    ((isNoetherianRing_iff_ideal_fg _).mp inferInstance)
  let : Countable (FinitePlace E) := Function.Injective.countable
    (f := fun v : FinitePlace E => v.maximalIdeal.asIdeal)
    (fun _ _ h => FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h))
  infer_instance

abbrev Worlds := Σ α : K, Place (pointField α)

def initial (α : K) : Place (pointField α) :=
  .inl (InfinitePlace.mk (embed.comp (pointInclusion α)))

/-- The selected P works for arbitrary embeddings in each evaluation field. -/
def Selected (P : Set ℕ) : Prop :=
  ∀ (α : K) (v : Place (pointField α)) (φ : K →+* evaluationField v), ‖φ α‖ < 1 →
    Transfer P φ (φ α)

theorem exists_selected : ∃ P : Set ℕ, Large P ∧ Selected P := by
  let : Countable K := countable_K
  let : ∀ α : K, Countable (Place (pointField α)) := fun α => countable_places _
  let : ∀ w : Worlds, CharZero (evaluationField w.2) := by
    intro w
    obtain ⟨σ,_⟩ := evaluationEmbedding w.2 (pointInclusion w.1)
    exact charZero_of_injective_ringHom σ.injective
  obtain ⟨P,hP,h⟩ := simultaneous (fun w : Worlds => evaluationField w.2)
  exact ⟨P,hP,fun α v φ => h ⟨α,v⟩ φ α⟩

variable {F : Type} [NormedField F]

/-- One of the two families of Corollary 1.3, `G` (`b = false`) or `T` (`b = true`), at the point `z` of `F`, is algebraically independent over `K`, which acts on `F` by `φ`. -/
def Separate (P : Set ℕ) (φ : K →+* F) (z : F) (b : Bool) : Prop :=
  let _ := φ.toAlgebra
  AlgebraicIndependent K (fun S : Index P => value z b S.val)

/-- The two families of Corollary 1.3 together, at the point `z` of `F`, are algebraically independent over `K`, which acts on `F` by `φ`. -/
def Joint (P : Set ℕ) (φ : K →+* F) (z : F) : Prop :=
  let _ := φ.toAlgebra
  AlgebraicIndependent K (fun i : Bool × Index P => value z i.1 i.2.val)

variable {P : Set ℕ} {α : K}

theorem separate_at [ExternalInput.Logarithms] (sel : Selected P) (nz : α ≠ 0)
    (v : Place (pointField α)) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) (b : Bool) :
    Separate P φ (φ α) b := by
  refine assemble (sel α v φ lt) (fun _ => b) id
    (fun _ _ h => (Prod.mk.inj h).2) (fun n _ => ?_)
  cases b
  · exact finite_G_place v φ nz lt
  · exact finite_T_place v φ nz lt

/-- Connect 1.2 itself to the separate complex conclusion. -/
theorem separate_complex_T (sel : Selected P) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    Separate P embed (embed α) true :=
  assemble (sel α (initial α) embed lt) (fun _ => true) id
    (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ => finite_T_complex nz lt)

theorem joint_of_rank {φ : K →+* F} {z : F} (tr : Transfer P φ z) (rank : RankAt φ z) :
    Joint P φ z :=
  assemble tr Prod.fst Prod.snd (fun _ _ h => h) (fun _ _ => finite_joint rank _)

theorem joint_complex [ExternalInput.Evertse] (sel : Selected P) (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) (e : ℕ) (he : 1 ≤ e) (ps : PisotSalem α e) :
    Joint P embed (embed α) := by
  apply joint_of_rank (sel α (initial α) embed lt)
  unfold RankAt
  intro _ U hs L I _ B reg
  obtain ⟨y,hy,rank,_⟩ := theorem_2_1_b hs B reg α nz lt e he ps.1 ps.2
  exact ⟨y,hy,rank⟩

theorem joint_reciprocal [ExternalInput.Evertse] (sel : Selected P) (b : ℤ) (hb : 2 ≤ b) :
    Joint P embed (1 / (b : ℂ)) := by
  have pos : 1 < (b : ℝ) := by exact_mod_cast (show (1:ℤ) < b by omega)
  have nz : 1 / (b : K) ≠ 0 := one_div_ne_zero (by exact_mod_cast (show b ≠ 0 by omega))
  have eq : embed (1 / (b : K)) = 1 / (b : ℂ) := by simp
  have lt : ‖embed (1 / (b : K))‖ < 1 := by
    rw [eq,norm_div,norm_one,Complex.norm_intCast,abs_of_pos (by linarith : 0 < (b:ℝ))]
    exact (div_lt_iff₀ (by linarith : 0 < (b:ℝ))).mpr (by simpa using pos)
  rw [← eq]
  apply joint_complex sel nz lt 1 (by decide)
  let β := (embed (1 / (b : K)))⁻¹ ^ 1
  have eb : β = (b : ℂ) := by simp [β]
  have int : IsIntegral ℤ β := eb.symm ▸ (isIntegral_intCast b : IsIntegral ℤ (b:ℂ))
  refine ⟨int,fun σ => ?_⟩
  have g : IntermediateField.AdjoinSimple.gen ℚ β = (b : ℚ⟮β⟯) := by
    apply Subtype.ext
    change β = ((b : ℚ⟮β⟯) : ℂ)
    simpa using eb
  have fixed : σ (IntermediateField.AdjoinSimple.gen ℚ β) = β := by
    rw [g,map_intCast]
    exact eb.symm
  exact fun ne => (ne fixed).elim

/-- The chosen embeddings are fixed before the common place. Both 2.1(c) and 17.3
return the quantifier over lists inside the existential. -/
theorem joint_common [ExternalInput.Evertse] (sel : Selected P) (nz : α ≠ 0)
    (r : PlaceRealization (pointField α))
    (σ : (v : Place (pointField α)) → K →+* evaluationField v)
    (ext : ∀ v (x : pointField α), σ v (x : K) = r.inclusion v (completionEmbedding v x))
    (v₀ : Place (pointField α)) (lt : ‖σ v₀ α‖ < 1) :
    ∃ v, ‖σ v α‖ < 1 ∧ Joint P (σ v) (σ v α) := by
  have common : ∃ v, ‖σ v α‖ < 1 ∧ RankAt (σ v) (σ v α) := by
    by_cases small : ‖embed α‖ < 1
    · obtain ⟨v,hv,spec⟩ := theorem_2_1_c α nz small r σ ext
      refine ⟨v,hv,?_⟩
      unfold RankAt
      intro _ U hs L I _ B reg
      obtain ⟨y,hy,rank,_⟩ := spec U hs L I B reg
      exact ⟨y,hy,rank⟩
    · obtain ⟨v,hv,spec⟩ := corollary_17_3 α nz r σ ext v₀ lt
      refine ⟨v,hv,?_⟩
      unfold RankAt
      intro _ U hs L I _ B reg
      obtain ⟨y,hy,rank,_⟩ := spec U hs L I B reg
      exact ⟨y,hy,rank⟩
  obtain ⟨v,hv,rank⟩ := common
  exact ⟨v,hv,joint_of_rank (sel α v _ hv) rank⟩

/-- A bare contracting place suffices. Construct the extensions of the
base embeddings, so the common-place statement cannot be vacuous. -/
theorem joint_exists [ExternalInput.Evertse] (sel : Selected P) (nz : α ≠ 0)
    (contracts : ∃ v : Place (pointField α), mag v (pointGenerator α) < 1) :
    ∃ (v : Place (pointField α)) (φ : K →+* evaluationField v),
      (∀ x : pointField α, φ (x : K) = evaluationInclusion v (completionEmbedding v x)) ∧
      mag v (pointGenerator α) < 1 ∧ ‖φ α‖ < 1 ∧ Joint P φ (φ α) := by
  choose σ restr using fun v : Place (pointField α) => evaluationEmbedding v (pointInclusion α)
  have extend (v) (x : pointField α) :
      σ v (x : K) = evaluationInclusion v (completionEmbedding v x) :=
    DFunLike.congr_fun (restr v) x
  have norm (v) : ‖σ v α‖ = mag v (pointGenerator α) :=
    norm_evaluationPoint defaultPlaceRealization (restr v) (pointGenerator α)
  obtain ⟨v₀,h₀⟩ := contracts
  obtain ⟨v,hv,ai⟩ := joint_common sel nz defaultPlaceRealization σ extend v₀
    ((norm v₀).trans_lt h₀)
  exact ⟨v,σ v,extend v,(norm v).symm.trans_lt hv,hv,ai⟩

end CandidateI.InfinitePrimes
