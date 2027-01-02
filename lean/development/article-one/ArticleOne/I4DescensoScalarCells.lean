import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoScalarDescent
import ArticleOne.I4DescensoScalarLocalNorm

namespace I4Descenso.Scalar
open ArticleI NumberField Finset Real IntermediateField Mesh
open scoped Classical
noncomputable section

private theorem mapIntEval {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    (q : Polynomial ℤ) (x : F) :
    φ (q.eval₂ (Int.castRingHom F) x) = q.eval₂ (Int.castRingHom E) (φ x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun n => map_intCast φ n

variable {K : Type} [Field K] [NumberField K]

theorem finiteNormInt (v : FinitePlace K) (n : ℤ) :
    ‖(n : FiniteAlgebraic v)‖ = v (n:K) := by
  change ‖(n : FiniteAlgebraic v)‖ = mag (.inr v) (n:K)
  rw [← norm_completionEmbedding (.inr v),map_intCast]
  rw [← norm_finiteAlgebraicInclusion v,map_intCast]

theorem finiteIntegerLower (v : FinitePlace K) (n : ℤ) (ne : n ≠ 0) :
    exp (-((placeDegree K:ℝ) * log (n.natAbs:ℝ))) ≤ ‖(n : FiniteAlgebraic v)‖ := by
  have pos := Int.natAbs_pos.mpr ne
  have pn : (0:ℝ) < n.natAbs := by exact_mod_cast pos
  rw [finiteNormInt,exp_neg,exp_nat_mul,exp_log pn]
  have eq : v (n:K) = v (n.natAbs:K) := by
    rw [Nat.cast_natAbs]
    rcases le_total 0 n with h|h
    · simp [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg,map_neg_eq_map]
  rw [eq,inv_eq_one_div,div_le_iff₀ (pow_pos pn _)]
  simpa only [mul_comm] using finiteLower v pos

/-- At each original completion, the Liouville lower bound is for its own
norm. The spectral extension used at a finite place is isometric. -/
theorem completionLiouville (v : Place K) (y : completion K v)
    (alg : IsAlgebraic ℚ y) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : Polynomial ℤ), q.natDegree ≤ D →
      q.eval₂ (Int.castRingHom (completion K v)) y ≠ 0 →
      exp (- (B * (1 + uniHeight q))) ≤ ‖q.eval₂ (Int.castRingHom (completion K v)) y‖ := by
  let L := ℚ⟮y⟯
  let _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional alg.isIntegral
  let _ : NumberField L := NumberField.mk
  let z : L := ⟨y,IntermediateField.mem_adjoin_simple_self ℚ y⟩
  let φ : L →+* completion K v := (IntermediateField.val L).toRingHom
  have py : φ z = y := rfl
  have pe (q : Polynomial ℤ) :
      φ (q.eval₂ (Int.castRingHom L) z) = q.eval₂ (Int.castRingHom (completion K v)) y := by
    rw [mapIntEval,py]
  cases v with
  | inl v =>
    let w : InfinitePlace L := InfinitePlace.mk φ
    obtain ⟨B,hB,lower⟩ := numberFieldLiouville z D
    refine ⟨B,hB,fun q deg nz => ?_⟩
    have neq : q.eval₂ (Int.castRingHom L) z ≠ 0 := fun h =>
      nz (by rw [← pe,h,map_zero])
    have bound := lower (.inl w) q deg neq
    change exp (-(B * (1 + uniHeight q))) ≤ ‖φ (q.eval₂ (Int.castRingHom L) z)‖ at bound
    rwa [pe] at bound
  | inr v =>
    let _ : IsAlgClosed (FiniteAlgebraic v) := by unfold FiniteAlgebraic; infer_instance
    let ψ := finiteAlgebraicInclusion v
    let _ := charZero_of_injective_ringHom ψ.injective
    let β := (ψ.comp φ).toRatAlgHom
    have upper (n : ℤ) : ‖(n:FiniteAlgebraic v)‖ ≤ (n.natAbs:ℝ) := by
      rw [finiteNormInt]
      by_cases nz : n = 0
      · simp [nz]
      · exact (finiteInt v n).trans (by exact_mod_cast (show 1 ≤ n.natAbs from Int.natAbs_pos.mpr nz))
    obtain ⟨B,hB,lower⟩ := embeddedLiouville β z D upper (Nat.cast_nonneg (placeDegree K))
      (finiteIntegerLower v)
    refine ⟨B,hB,fun q deg nz => ?_⟩
    have eq : q.eval₂ (Int.castRingHom (FiniteAlgebraic v)) (β z) =
        ψ (q.eval₂ (Int.castRingHom (completion K (.inr v))) y) := by
      rw [mapIntEval,← py]
      rfl
    have h := lower q deg (by rw [eq]; exact (map_ne_zero ψ).mpr nz)
    simpa only [eq,ψ,norm_finiteAlgebraicInclusion] using h

variable {I : Type} [Fintype I] {S : Alphabet} {α : K}

/-- Uniform lower bound over the actual finite set of contracting places. -/
theorem localLowerOfAlgebraic (A : Data S I) (α : K) (ne : α ≠ 0)
    (ex : ∃ v : Place K, mag v α < 1)
    (alg : ∀ v : Place K, mag v α < 1 → IsAlgebraic ℚ (scalarValue A α v)) (D : ℕ) :
    LocalLower A α D := by
  let V := {v // v ∈ contractingList α ne}
  have localBound (w : V) := completionLiouville w.val (scalarValue A α w.val)
    (alg w.val ((memContractingList ne w.val).mp w.property)) D
  choose B bp bound using localBound
  obtain ⟨v,hv⟩ := ex
  have hn : (univ : Finset V).Nonempty :=
    ⟨⟨v,(memContractingList ne v).mpr hv⟩,mem_univ _⟩
  let M := (univ : Finset V).sup' hn B
  have bd (w : V) : B w ≤ M := Finset.le_sup' B (mem_univ w)
  refine ⟨M, (bp _).trans_le (bd (⟨v,(memContractingList ne v).mpr hv⟩ : V)), ?_⟩
  intro w lt q deg neq
  let a : V := ⟨w,(memContractingList ne w).mpr lt⟩
  refine le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (bd a) ?_)))
    (bound a q deg neq)
  have nonneg : 0 ≤ uniHeight q := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  linarith

/-- Scalar descent for the supported integral-basis types of Data. -/
theorem scalarcells [ExternalInput.Evertse] {p : ℕ} (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (supportedWeights A i).Infinite)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ v : Place K, mag v α < 1 ∧ Transcendental ℚ (scalarValue A α v) :=
  scalarDescentOfLower hs many A growth distinct someInfinite ne ex
    (fun alg D => localLowerOfAlgebraic (trimmed A) α ne ex alg D)

theorem scalarcells_markOne [ExternalInput.Evertse] {p : ℕ} (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (supportedWeights A i).Infinite)
    (ι : K →+* ℂ) (mark : Mark.Condition ι α 1) (gen : ℚ⟮α⟯ = ⊤) :
    Transcendental ℚ (∑ i, valueAt (ι α) (input A.columns i)) :=
  markOneOfPlace A ι mark gen
    (scalarcells hs many A growth distinct someInfinite mark.ne_zero
      ⟨.inl (InfinitePlace.mk ι),mark.inside.2⟩)

end
end I4Descenso.Scalar
