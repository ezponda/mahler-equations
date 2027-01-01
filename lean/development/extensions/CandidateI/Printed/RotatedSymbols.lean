import CandidateI.Printed.RotatedCopies
import ArticleOne.I4BaseOperators

/-!
# Lemma 5.8 (`rotcopies`) for the printed quotient `𝒬_T / I_p`

Article I, Section 5 (`orders.tex`, lines 64 to 76 and 656 to 660). `S` is the alphabet of the numerators
and `T` the set of primes allowed in the reduced denominators.

* `Symbols S T`: the vectors `B = (B_Θ)` with finitely many nonzero entries, each of them a fraction
  `N / D` with `D(0) = 1` and `D` a polynomial in the variables of `T`;
* `PolynomialVectors S T`: the ones with polynomial entries, and `ClassSpace S T = 𝒬_T` the quotient;
* `classMap`: `[B] ↦ F_B + K(z)`, injective by the rationality criterion (Lemma 3.2);
* `Fixed hs T p = I_p`: the classes fixed by `Γ`, which acts by `g_ξ f(z) = f(ξz)`;
* `MovingClasses hs T p = 𝒬_T / I_p`, and `toMoving`, the map from it induced by `B ↦ F_B`, injective; the
  subspaces `g_i V` are taken in its target, on which `Γ` acts by `rotations`.

Lemma 5.8 is `rotated_copies_symbols`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet}

/-- The vectors `(B_Θ)` of power series in the operators, with finitely many nonzero entries. -/
abbrev Vectors (S : Alphabet) := Option Label →₀ RowRing S

instance vectorsGroup (S : Alphabet) : AddCommGroup (Vectors S) := Finsupp.instAddCommGroup

instance vectorsModule (S : Alphabet) : Module K (Vectors S) := Finsupp.module _ _

/-- The symbols whose denominators involve only the variables of `T`. -/
def Symbols (S T : Alphabet) : Submodule K (Vectors S) where
  carrier := {B | ∀ Θ, ∃ D N : MvPolynomial S K, constantCoeff D = 1 ∧ (∀ x ∈ D.vars, x.val ∈ T) ∧
    (D : RowRing S) * B Θ = N}
  zero_mem' Θ := ⟨1, 0, map_one _, by simp, by simp⟩
  add_mem' := by
    intro A B hA hB Θ
    obtain ⟨D, N, one, vars, eq⟩ := hA Θ
    obtain ⟨D', N', one', vars', eq'⟩ := hB Θ
    refine ⟨D * D', D' * N + D * N', by rw [map_mul, one, one', one_mul], fun x hx => ?_, ?_⟩
    · rcases Finset.mem_union.mp (vars_mul D D' hx) with h | h
      · exact vars x h
      · exact vars' x h
    · rw [Finsupp.add_apply, coe_mul, coe_add, coe_mul, coe_mul, ← eq, ← eq']
      ring
  smul_mem' := by
    intro c B hB Θ
    obtain ⟨D, N, one, vars, eq⟩ := hB Θ
    exact ⟨D, c • N, one, vars, by rw [Finsupp.smul_apply, mul_smul_comm, eq, coe_smul]⟩

/-- The symbols with polynomial entries. -/
def PolynomialVectors (S T : Alphabet) : Submodule K (Symbols S T) where
  carrier := {B | ∀ Θ, B.1 Θ ∈ polynomialRows S}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hA hB Θ := Submodule.add_mem _ (hA Θ) (hB Θ)
  smul_mem' c _ hB Θ := Submodule.smul_mem _ c (hB Θ)

/-- `𝒬_T`. -/
abbrev ClassSpace (S T : Alphabet) := Symbols S T ⧸ PolynomialVectors S T

/-- `B ↦ F_B`. -/
def toSeries (hs : PrimeSet S) (T : Alphabet) : Symbols S T →ₗ[K] Series :=
  (Finsupp.lsum K fun Θ => operatorSeries hs (basisSeed Θ)) ∘ₗ (Symbols S T).subtype

theorem toSeries_action (hs : PrimeSet S) (T : Alphabet) (B : Symbols S T) :
    toSeries hs T B = action hs fun j : (B.1.support : Labels) => B.1 j.val :=
  (Finset.sum_coe_sort B.1.support fun Θ => operatorSeries hs (basisSeed Θ) (B.1 Θ)).symm

theorem symbol_regular {T : Alphabet} (B : Symbols S T) (Θ : Option Label) :
    RegularOperator S (B.1 Θ) := by
  obtain ⟨D, N, one, -, eq⟩ := B.2 Θ
  exact ⟨N, D, one, eq⟩

/-- Lemma 3.2 on `Symbols S T`: `F_B` is rational exactly when `B` is a polynomial vector. -/
theorem rational_iff_polynomial (hs : PrimeSet S) (T : Alphabet) (B : Symbols S T) :
    toSeries hs T B ∈ rational ↔ B ∈ PolynomialVectors S T := by
  have h := actionCriterion hs (fun (_ : Unit) (j : (B.1.support : Labels)) => B.1 j.val)
    (fun _ j => symbol_regular B j.val) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h
  rw [toSeries_action, h]
  refine ⟨fun k Θ => ?_, fun k j => k j.val⟩
  by_cases hΘ : Θ ∈ B.1.support
  · exact k ⟨Θ, hΘ⟩
  · rw [Finsupp.notMem_support_iff.mp hΘ]
    exact Submodule.zero_mem _

/-- `[B] ↦ F_B + K(z)`. -/
def classMap (hs : PrimeSet S) (T : Alphabet) : ClassSpace S T →ₗ[K] Classes :=
  (PolynomialVectors S T).liftQ (cl ∘ₗ toSeries hs T) fun B hB =>
    (Submodule.Quotient.mk_eq_zero rational).mpr ((rational_iff_polynomial hs T B).mpr hB)

theorem classMap_mk (hs : PrimeSet S) (T : Alphabet) (B : Symbols S T) :
    classMap hs T ((PolynomialVectors S T).mkQ B) = cl (toSeries hs T B) := rfl

theorem classMap_injective (hs : PrimeSet S) (T : Alphabet) : Function.Injective (classMap hs T) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective _ c
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((rational_iff_polynomial hs T B).mp ((Submodule.Quotient.mk_eq_zero rational).mp hc))

/-- The action of `Γ` on the classes modulo `K(z)`: `g_ξ (f + K(z)) = f(ξz) + K(z)`. -/
def rotateClass {p : ℕ} (g : Rot p) : Classes →ₗ[K] Classes :=
  rational.mapQ rational (rotate g) fun _ h => rotateRational g h

/-- `I_p`: the classes of `𝒬_T` fixed by `Γ`. -/
def Fixed (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Submodule K (ClassSpace S T) where
  carrier := {c | ∀ g : Rot p, rotateClass g (classMap hs T c) = classMap hs T c}
  zero_mem' g := by rw [map_zero, map_zero]
  add_mem' ha hb g := by rw [map_add, map_add, ha g, hb g]
  smul_mem' k _ hc g := by rw [map_smul, map_smul, hc g]

theorem mem_fixed (hs : PrimeSet S) (T : Alphabet) (p : ℕ) (B : Symbols S T) :
    (PolynomialVectors S T).mkQ B ∈ Fixed hs T p ↔ mobile p (toSeries hs T B) = 0 :=
  (kernel_iff p (toSeries hs T B)).symm

/-- The map from `𝒬_T` to the series modulo the series with class fixed by `Γ`. -/
def classMoving (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : ClassSpace S T →ₗ[K] Moving p :=
  (PolynomialVectors S T).liftQ (mobile p ∘ₗ toSeries hs T) fun B hB =>
    (Submodule.Quotient.mk_eq_zero (fixedMod p)).mpr
      (rationalFixed p ((rational_iff_polynomial hs T B).mpr hB))

theorem classMoving_eq_zero (hs : PrimeSet S) (T : Alphabet) (p : ℕ) (c : ClassSpace S T) :
    classMoving hs T p c = 0 ↔ c ∈ Fixed hs T p := by
  obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective _ c
  exact (mem_fixed hs T p B).symm

/-- `𝒬_T / I_p`. -/
def MovingClasses (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Type := ClassSpace S T ⧸ Fixed hs T p

instance movingGroup (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : AddCommGroup (MovingClasses hs T p) :=
  Submodule.Quotient.addCommGroup (Fixed hs T p)

instance movingModule (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Module K (MovingClasses hs T p) :=
  Submodule.Quotient.module (Fixed hs T p)

/-- The map from `𝒬_T / I_p` induced by `B ↦ F_B`. -/
def toMoving (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : MovingClasses hs T p →ₗ[K] Moving p :=
  (Fixed hs T p).liftQ (classMoving hs T p) fun c hc => (classMoving_eq_zero hs T p c).mpr hc

theorem toMoving_injective (hs : PrimeSet S) (T : Alphabet) (p : ℕ) :
    Function.Injective (toMoving hs T p) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (Fixed hs T p) c
  exact (Submodule.Quotient.mk_eq_zero (Fixed hs T p)).mpr ((classMoving_eq_zero hs T p c).mp hc)

/-- **Lemma 5.8 (`rotcopies`)**, for `𝒬_T / I_p`. Let `V` be a finite-dimensional subspace of `𝒬_T / I_p`.
For each `k ≥ 1` there are `g₁ = 1, g₂, …, g_k ∈ Γ` for which the sum of the subspaces `g_i V` is direct.
`𝒬_T / I_p` is identified with its image under the injective map `toMoving` (`[B] ↦ F_B`), where `Γ` acts
by `f(z) ↦ f(ξz)`. Uses: none.
Difference: `T` and `p` need no relation, and the seeds may have any conductor. -/
theorem rotated_copies_symbols {p : ℕ} (hp : p.Prime) (hs : PrimeSet S) (T : Alphabet)
    (V : Submodule K (MovingClasses hs T p)) [FiniteDimensional K V] {k : ℕ} (hk : 0 < k) :
    ∃ g : Fin k → Rot p, g ⟨0, hk⟩ = 1 ∧
      iSupIndep fun j => (V.map (toMoving hs T p)).map (rotations p (g j)) := by
  have fin : FiniteDimensional K (V.map (toMoving hs T p)) := inferInstance
  refine rotated_copies hp hs (V.map (toMoving hs T p)) (fun v hv => ?_) hk
  obtain ⟨c, -, rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (Fixed hs T p) c
  obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective (PolynomialVectors S T) c
  refine ⟨toSeries hs T B, ?_, rfl⟩
  rw [toSeries_action]
  exact solutions hs (fun (_ : Unit) (j : (B.1.support : Labels)) => B.1 j.val)
    (fun _ j => symbol_regular B j.val) ()

end CandidateI.Printed
