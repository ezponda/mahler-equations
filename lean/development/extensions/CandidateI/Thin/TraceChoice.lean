import CandidateI.Thin.TraceScope3
import CandidateI.Thin.FinalShare
import ArticleOne.I4BasePrimitiveSeeds

/-!
# The trace does not depend on the choice of symbols

Article I defines the trace of a list in `𝓕` through the symbols of its functions in a common
alphabet and states that it does not depend on that choice. Here:

* `trace_finite_iff_of_action_eq`: if `F_{B_i} = F_{B'_i}` for all `i`, with `B` regular over a
  prime alphabet `S` and `B'` regular over a prime alphabet `T` (any labels), then
  `Λ_p(B)` is finite iff `Λ_p(B')` is finite. Proof: widen both lists to `S ∪ T`
  (`widenList`, which keeps the functions and the support of the list), extend both by zero to the
  union of the labels (`zeroExt`, same functions and same support), and apply the injectivity of
  `B ↦ F_B` (`I4Base.PrimitiveSeeds.action_injective`): the two lists over `S ∪ T` coincide, so
  `B` and `B'` have the same support `𝒮 ⊂ ℕ`. Both traces are then carried injectively by
  extension by zero onto `Λ_{S∪T}(𝒮) ∩ {x_p = 0}` (`Fam.limSupport_extend`), also when `p` is
  outside the alphabet (where the condition `x_p = 0` is empty, as in `trace`).
* `trace_eq_of_action_eq`: the two traces are equal after extension by zero to `S ∪ T`.
* `exists_trace_point_of_A1_any`: under the hypotheses of Theorem A(1) there is one prime `p`
  at which the trace has at most one point, for every choice of regular symbols of the `f_i`; it is
  finite there (`exists_finite_trace_of_A1_any`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open ArticleI ArticleI.Manuscript I4Contacto Finset MvPolynomial I4Base.Operators
open CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Choice
noncomputable section

theorem extZero_injective {S U : Alphabet} (incl : S ⊆ U) :
    Function.Injective (Fam.extZero (S := S) (S' := U)) := by
  intro x y h
  funext q
  have := congrFun h ⟨q.val, incl q.2⟩
  simpa [Fam.extZero, q.2] using this

/-- Extending the labels by zero does not change the support of the list. -/
theorem listSupport_zeroExt {S : Alphabet} {L L' : Labels} {I : Type} (sub : L ⊆ L')
    (C : I → L → RowRing S) :
    listSupport (fun i => zeroExt L' (C i)) = listSupport C := by
  ext n
  constructor
  · rintro ⟨i, j, a, h, rfl⟩
    by_cases hj : j.val ∈ L
    · refine ⟨i, ⟨j.val, hj⟩, a, ?_, rfl⟩
      simpa [zeroExt, hj] using h
    · exact absurd (by simp [zeroExt, hj]) h
  · rintro ⟨i, j, a, h, rfl⟩
    refine ⟨i, ⟨j.val, sub j.2⟩, a, ?_, rfl⟩
    simpa [zeroExt, j.2] using h

/-- The trace at `p`, extended by zero to a larger alphabet. -/
theorem trace_widen {S U : Alphabet} (hs : PrimeSet S) (incl : S ⊆ U) {L : Labels}
    {I : Type} (A : I → L → RowRing S) (p : ℕ) :
    Fam.limSupport U (listSupport A) ∩ {y : ↥U → ℝ | ∀ h : p ∈ U, y ⟨p, h⟩ = 0} =
      Fam.extZero '' trace A p := by
  have sm : ∀ s ∈ listSupport A, s.primeFactors ⊆ S := fun s h => (listSupport_smooth hs A s h).2
  rw [Fam.limSupport_extend incl sm]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, ⟨by rw [limitingSupport_eq]; exact hx, fun h => ?_⟩, rfl⟩
    have := h0 (incl h)
    simpa [Fam.extZero, h] using this
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    rw [limitingSupport_eq] at hx
    refine ⟨⟨x, hx, rfl⟩, fun h => ?_⟩
    by_cases hp : p ∈ S
    · simpa [Fam.extZero, hp] using h0 hp
    · simp [Fam.extZero, hp]

/-- **Two choices of symbols of the same functions have the same trace**, after extension by zero to
the union of the alphabets. -/
theorem trace_eq_of_action_eq {S T : Alphabet} (hS : PrimeSet S) (hT : PrimeSet T)
    {L L' : Labels} {I : Type} (B : I → L → RowRing S) (B' : I → L' → RowRing T)
    (reg : ∀ i j, RegularOperator S (B i j)) (reg' : ∀ i j, RegularOperator T (B' i j))
    (eq : ∀ i, action hS (B i) = action hT (B' i)) (p : ℕ) :
    (Fam.extZero '' trace B p : Set (↥(S ∪ T) → ℝ)) = Fam.extZero '' trace B' p := by
  have hU : PrimeSet (S ∪ T) := fun q hq => (mem_union.mp hq).elim (hS q) (hT q)
  have iS : S ⊆ S ∪ T := subset_union_left
  have iT : T ⊆ S ∪ T := subset_union_right
  have lS : L ⊆ L ∪ L' := subset_union_left
  have lT : L' ⊆ L ∪ L' := subset_union_right
  have hC : (fun i => zeroExt (L ∪ L') (widenList iS B i)) =
      (fun i => zeroExt (L ∪ L') (widenList iT B' i)) := by
    funext i
    have h1 : action hU (zeroExt (L ∪ L') (widenList iS B i)) =
        action hU (zeroExt (L ∪ L') (widenList iT B' i)) := by
      rw [zeroExt_action hU lS, zeroExt_action hU lT, widen_action iS hS hU reg i,
        widen_action iT hT hU reg' i]
      exact eq i
    exact I4Base.PrimitiveSeeds.action_injective hU h1
  have e : listSupport B = listSupport B' := by
    rw [← widen_support iS B, ← widen_support iT B', ← listSupport_zeroExt lS (widenList iS B),
      ← listSupport_zeroExt lT (widenList iT B')]
    exact congrArg listSupport hC
  rw [← trace_widen hS iS B p, ← trace_widen hT iT B' p, e]

/-- **The finiteness of the trace does not depend on the symbols.** -/
theorem trace_finite_iff_of_action_eq {S T : Alphabet} (hS : PrimeSet S) (hT : PrimeSet T)
    {L L' : Labels} {I : Type} (B : I → L → RowRing S) (B' : I → L' → RowRing T)
    (reg : ∀ i j, RegularOperator S (B i j)) (reg' : ∀ i j, RegularOperator T (B' i j))
    (eq : ∀ i, action hS (B i) = action hT (B' i)) (p : ℕ) :
    (trace B p).Finite ↔ (trace B' p).Finite := by
  rw [← Set.finite_image_iff fun _ _ _ _ hab => extZero_injective (subset_union_left (s₂ := T)) hab,
    trace_eq_of_action_eq hS hT B B' reg reg' eq p,
    Set.finite_image_iff fun _ _ _ _ hab => extZero_injective subset_union_right hab]

/-- **Theorem A(1) gives a prime at which the trace has at most one point, for every choice of
symbols.** -/
theorem exists_trace_point_of_A1_any {S : Alphabet} {I : Type} [Fintype I] (hs : PrimeSet S)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0) {f : I → Series}
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ ∀ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i j, RegularOperator T (B i j)) → (∀ i, f i = action hT (B i)) →
        (trace B p).Subsingleton := by
  obtain ⟨T₀, hT₀, L₀, B₀, -, reg₀, eq₀, p, hp, point⟩ :=
    CandidateI.Thin.Scope3.exists_trace_point_of_A1 hs P hP hz hr hd
  refine ⟨p, hp, fun T hT L B reg eq => ?_⟩
  have h := trace_eq_of_action_eq hT₀ hT B₀ B reg₀ reg (fun i => (eq₀ i).symm.trans (eq i)) p
  have h1 := point.image (Fam.extZero (S := T₀) (S' := T₀ ∪ T))
  rw [h] at h1
  exact fun x hx y hy => extZero_injective subset_union_right
    (h1 (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))

/-- **Theorem A(1) gives a prime with finite trace for every choice of symbols.** -/
theorem exists_finite_trace_of_A1_any {S : Alphabet} {I : Type} [Fintype I] (hs : PrimeSet S)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0) {f : I → Series}
    (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ ∀ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i j, RegularOperator T (B i j)) → (∀ i, f i = action hT (B i)) →
        (trace B p).Finite := by
  obtain ⟨p, hp, h⟩ := exists_trace_point_of_A1_any hs P hP hz hr hd
  exact ⟨p, hp, fun T hT L B reg eq => (h T hT L B reg eq).finite⟩

end
end CandidateI.Thin.Choice
