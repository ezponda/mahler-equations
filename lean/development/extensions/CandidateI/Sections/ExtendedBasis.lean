import ArticleOne.BRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Article I: a basis of classes chosen over `ℚ` remains a basis over a larger field

Two proofs of the article choose a basis of classes over `ℚ` and use it over a larger field, "by expanding a putative dependence in a number
field basis". Here the coordinates of the larger field are its `ℚ`-linear functionals.

* `independent_modulo_extension`: the general statement, for functions `X → k` modulo a subspace.
* `periodic_classes_extend`: Section 15, proof of Theorem B: independence of sequences modulo periodic sequences passes from `ℚ` to `ℂ`.
* `polynomial_classes_extend`: Section 13, `Return to the original coordinates`: independence of power series modulo polynomials passes from
  `ℚ` to `K`.
* `coefficient_matrix_rank`: Section 13: the coefficient matrix of the original classes in an independent list has rank `r`, the dimension of their
  span.
-/

set_option autoImplicit false

namespace CandidateI.Sections

/-- Let `k ⊆ K` be fields, `W` a `k`-space of functions `X → k`, and `W'` a `K`-space of functions `X → K` whose images by the `k`-linear
functionals of `K` lie in `W`. Functions independent over `k` modulo `W` are independent over `K` modulo `W'`. -/
theorem independent_modulo_extension {k K X ι : Type*} [Field k] [Field K] [Algebra k K] (W : Submodule k (X → k)) (W' : Submodule K (X → K))
    (h : ∀ w ∈ W', ∀ φ : K →ₗ[k] k, (fun x => φ (w x)) ∈ W) {v : ι → X → k} (ind : LinearIndependent k fun i => W.mkQ (v i)) :
    LinearIndependent K fun i => W'.mkQ fun x => algebraMap k K (v i x) := by
  classical
  rw [linearIndependent_iff'] at ind ⊢
  intro s c hc i hi
  have mem : (∑ j ∈ s, c j • fun x => algebraMap k K (v j x)) ∈ W' := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using hc
  refine (Module.forall_dual_apply_eq_zero_iff k (c i)).mp fun φ => ?_
  refine ind s (fun j => φ (c j)) ?_ i hi
  have e : (∑ j ∈ s, φ (c j) • v j) = fun x => φ ((∑ j ∈ s, c j • fun x => algebraMap k K (v j x)) x) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (c j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hw := h _ mem φ
  rw [← e, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum] at hw
  simpa only [map_smul] using hw

/-- The sequences that are periodic on the positive integers; for the field of algebraic numbers, `I6B.periods`. -/
def periodicSequences (F : Type*) [Field F] : Submodule F (ℕ → F) where
  carrier := {a | ∃ T : ℕ, 0 < T ∧ ∀ n m : ℕ, 0 < n → 0 < m → n % T = m % T → a n = a m}
  zero_mem' := ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨T, hT, ha⟩ ⟨U, hU, hb⟩
    refine ⟨T * U, Nat.mul_pos hT hU, fun n m hn hm e => ?_⟩
    have e' : n ≡ m [MOD T * U] := e
    change a n + b n = a m + b m
    rw [ha n m hn hm (e'.of_mul_right U), hb n m hn hm (e'.of_mul_left T)]
  smul_mem' := by
    rintro c a ⟨T, hT, ha⟩
    exact ⟨T, hT, fun n m hn hm e => congrArg (c * ·) (ha n m hn hm e)⟩

theorem mem_periodicSequences (a : ℕ → ArticleI.K) : a ∈ periodicSequences ArticleI.K ↔ I6B.Periodic a := Iff.rfl

/-- **Section 15, proof of Theorem B**: a list of rational sequences whose classes modulo periodic sequences are independent over `ℚ` "remains
independent over `ℂ`", and over every field of characteristic zero. -/
theorem periodic_classes_extend {F ι : Type*} [Field F] [Algebra ℚ F] {v : ι → ℕ → ℚ}
    (ind : LinearIndependent ℚ fun i => (periodicSequences ℚ).mkQ (v i)) :
    LinearIndependent F fun i => (periodicSequences F).mkQ fun n => algebraMap ℚ F (v i n) := by
  refine independent_modulo_extension _ _ ?_ ind
  rintro w ⟨T, hT, hw⟩ φ
  exact ⟨T, hT, fun n m hn hm e => congrArg φ (hw n m hn hm e)⟩

/-- The coefficient families of polynomials in the variables `σ`. -/
def polynomialCoefficients (σ F : Type*) [Field F] : Submodule F ((σ →₀ ℕ) → F) where
  carrier := {a | (Function.support a).Finite}
  zero_mem' := by simp
  add_mem' := fun ha hb => (ha.union hb).subset (Function.support_add _ _)
  smul_mem' := fun c a ha => ha.subset fun x hx => by
    simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact right_ne_zero_of_mul hx

/-- **Section 13**, "Return to the original coordinates": a basis over `ℚ` of fractions modulo polynomials "remains a basis of their span over `K`
modulo polynomials". A fraction regular at the origin is given by its power series. -/
theorem polynomial_classes_extend {σ F ι : Type*} [Field F] [Algebra ℚ F] {v : ι → MvPowerSeries σ ℚ}
    (ind : LinearIndependent ℚ fun i => (polynomialCoefficients σ ℚ).mkQ (v i)) :
    LinearIndependent F fun i => (polynomialCoefficients σ F).mkQ (MvPowerSeries.map (algebraMap ℚ F) (v i)) := by
  refine independent_modulo_extension (polynomialCoefficients σ ℚ) (polynomialCoefficients σ F) ?_ ind
  intro w hw φ
  exact Set.Finite.subset hw fun x hx h0 => hx (by simp [h0])

/-- **Section 13**, "Return to the original coordinates": if the classes `u_j = Σ_i M_{ji} v_i` are written in an independent list `v`, the coefficient
matrix `M` has rank `r`, the dimension of the span of the `u_j`. -/
theorem coefficient_matrix_rank {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [Finite κ] {v : ι → V}
    (ind : LinearIndependent F v) (M : Matrix κ ι F) :
    M.rank = Module.finrank F (Submodule.span F (Set.range fun j => ∑ i, M j i • v i)) := by
  have inj : Function.Injective (Fintype.linearCombination F v) := linearIndependent_iff_injective_fintypeLinearCombination.mp ind
  have image : Submodule.span F (Set.range fun j => ∑ i, M j i • v i) =
      (Submodule.span F (Set.range M.row)).map (Fintype.linearCombination F v) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_row, image]
  exact (Submodule.equivMapOfInjective _ inj _).finrank_eq

end CandidateI.Sections
