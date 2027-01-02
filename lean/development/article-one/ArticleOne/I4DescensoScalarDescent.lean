import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoScalarPrune

namespace I4Descenso.Scalar
open ArticleI NumberField Finset Filter Real Mesh IntermediateField
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {α : K}
variable {S : Alphabet} {I : Type} [Fintype I]

def evaluates (A : Data S I) (α : K) (v : Place K) :
    Polynomial ℤ →+* completion K v :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (scalarValue A α v)

/-- The remaining local estimate for fixed algebraic values. The same constant
must work for all contracting places and all integer polynomials of degree at most D. -/
def LocalLower (A : Data S I) (α : K) (D : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ v : Place K, mag v α < 1 → ∀ q : Polynomial ℤ,
    q.natDegree ≤ D → evaluates A α v q ≠ 0 →
    exp (- (M * (1 + uniHeight q))) ≤ ‖evaluates A α v q‖

theorem integerCommonRelation (A : Data S I) (ne : α ≠ 0)
    (alg : ∀ v : Place K, mag v α < 1 → IsAlgebraic ℚ (scalarValue A α v)) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ ∀ v, mag v α < 1 → evaluates A α v P = 0 := by
  let V := {v // v ∈ contractingList α ne}
  have localRelation (v : V) : ∃ q : Polynomial ℤ, q ≠ 0 ∧ evaluates A α v.val q = 0 := by
    have h := alg v.val ((memContractingList ne v.val).mp v.property)
    obtain ⟨q,nz,root⟩ :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ (completion K v.val)).mpr h
    exact ⟨q,nz,root⟩
  choose q nz root using localRelation
  refine ⟨∏ v, q v, Finset.prod_ne_zero_iff.mpr (fun v _ => nz v),?_⟩
  intro v lt
  let w : V := ⟨v,(memContractingList ne v).mpr lt⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (mem_univ w) (root w)

theorem scalarDescentOfLower [ExternalInput.Evertse] {p : ℕ} (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (distinct : Function.Injective A.kind)
    (someInfinite : ∃ i, (supportedWeights A i).Infinite)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1)
    (lower : (∀ v : Place K, mag v α < 1 → IsAlgebraic ℚ (scalarValue (trimmed A) α v)) →
      ∀ D, LocalLower (trimmed A) α D) :
    ∃ v : Place K, mag v α < 1 ∧ Transcendental ℚ (scalarValue A α v) := by
  by_contra! fail
  let B := trimmed A
  have nonempty : Nonempty (infiniteColumns A) := by
    obtain ⟨i,hi⟩ := someInfinite
    exact ⟨⟨i,hi⟩⟩
  have alg (v : Place K) (lt : mag v α < 1) : IsAlgebraic ℚ (scalarValue B α v) :=
    (trimmedAlgebraicIff growth α v ne lt).mp (not_not.mp (fail v lt))
  have hasDegree : ∃ D : ℕ, ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree = D ∧
      ∀ v : Place K, mag v α < 1 → evaluates B α v P = 0 := by
    obtain ⟨P,nz,z⟩ := integerCommonRelation B ne alg
    exact ⟨P.natDegree,P,nz,rfl,z⟩
  let D := Nat.find hasDegree
  obtain ⟨P,nz,degree,relation⟩ := Nat.find_spec hasDegree
  obtain ⟨v₀,h₀⟩ := ex
  have dp : 0 < D := by
    by_contra! zero
    have c := Polynomial.eq_C_of_natDegree_eq_zero (degree.trans (Nat.eq_zero_of_le_zero zero))
    have ev := relation v₀ h₀
    rw [c] at ev
    change Polynomial.eval₂ (Int.castRingHom (completion K v₀)) (scalarValue B α v₀)
      (Polynomial.C (P.coeff 0)) = 0 at ev
    rw [Polynomial.eval₂_C] at ev
    have coeffzero := (Int.cast_eq_zero (α := completion K v₀)).mp ev
    exact nz (by rw [c,coeffzero,map_zero])
  obtain ⟨ρ,δ,m,η,params⟩ := parametersExist S.card D many
  obtain ⟨C,step⟩ := scalarStepUnbounded hs params dp B (trimmedGrowth growth)
    (trimmedDistinct distinct) (trimmedInfinite A) ne ⟨v₀,h₀⟩
  obtain ⟨M,mp,bd⟩ := lower alg D
  let V := contractingList α ne
  have hn : V.Nonempty := ⟨v₀,(memContractingList ne v₀).mpr h₀⟩
  let rates := V.image (fun v => -log (mag v α))
  have hrates : rates.Nonempty := hn.image _
  let r := rates.min' hrates
  have rpos : 0 < r := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp (Finset.min'_mem rates hrates)
    change 0 < rates.min' hrates
    rw [← eq]
    exact neg_pos.mpr (log_neg (mag_pos v ne) ((memContractingList ne v).mp hv))
  have decay (v : Place K) (lt : mag v α < 1) : r ≤ -log (mag v α) :=
    Finset.min'_le _ _ (mem_image_of_mem _ ((memContractingList ne v).mpr lt))
  let H := heightZ (sumPoly ℤ P : MvPolynomial (infiniteColumns A) ℤ)
  let N := M * (|H| + 1 + C)
  obtain ⟨L,large⟩ := eventually_atTop.1 (logLoss params.bounds.1 (by positivity : 0 < r/4) N)
  obtain ⟨Q,hQ,q,qnz,drop,size,small⟩ :=
    step P (degree.symm ▸ dp) degree.le relation L
  obtain ⟨_,lq,wp,loss⟩ := large Q hQ
  have qlt : q.natDegree < D := by omega
  have all : ∀ v : Place K, mag v α < 1 → evaluates B α v q = 0 := by
    intro v lt
    by_contra e
    have low := bd v lt q qlt.le e
    have up := small v lt
    change ‖evaluates B α v q‖ ≤ _ at up
    rw [Real.rpow_def_of_pos (mag_pos v ne)] at up
    have clash := Real.exp_le_exp.mp (low.trans up)
    have hsmall : M * (1 + uniHeight q) ≤ (r/4) * widthAt η Q := by
      refine le_trans (b := N * log Q) ?_ loss
      unfold N
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ mp.le
      rw [add_mul,add_mul,one_mul]
      have hH := mul_le_mul (le_abs_self H) lq (by positivity : (0:ℝ) ≤ 1) (abs_nonneg H)
      change uniHeight q ≤ H + C * log Q at size
      linarith
    have hcomp := mul_le_mul_of_nonneg_right (decay v lt)
      (by positivity : 0 ≤ (widthAt η Q:ℝ)/2)
    have positive : 0 < r * (widthAt η Q:ℝ) := mul_pos rpos (by exact_mod_cast wp)
    nlinarith
  exact Nat.find_min hasDegree qlt ⟨q,qnz,rfl,all⟩

/-- The only contracting place for Mark of exponent one in the field generated by the point. -/
theorem markOnePlace (ι : K →+* ℂ) (mark : Mark.Condition ι α 1)
    (gen : ℚ⟮α⟯ = ⊤) (v : Place K) (lt : mag v α < 1) :
    v = .inl (InfinitePlace.mk ι) := by
  cases v with
  | inl v => exact congrArg Sum.inl (mark.unique_infinite gen v lt)
  | inr v => exact (not_lt_of_ge (mark.finite v) lt).elim

theorem scalarValue_conj (A : Data S I) (z : ℂ) :
    (∑ i, valueAt ((starRingEnd ℂ) z) (input A.columns i)) =
      (starRingEnd ℂ) (∑ i, valueAt z (input A.columns i)) := by
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro i _
  unfold valueAt
  change _ = (starRingEnd ℂ) (∑' n, termAt z (input A.columns i) n)
  rw [Complex.conj_tsum]
  congr 1
  funext n
  simp only [termAt,map_mul,map_pow,map_ratCast]

/-- Specialize an existential-place assertion to the prescribed complex embedding. -/
theorem markOneOfPlace (A : Data S I) (ι : K →+* ℂ) (mark : Mark.Condition ι α 1)
    (gen : ℚ⟮α⟯ = ⊤)
    (existence : ∃ v : Place K, mag v α < 1 ∧ Transcendental ℚ (scalarValue A α v)) :
    Transcendental ℚ (∑ i, valueAt (ι α) (input A.columns i)) := by
  obtain ⟨v,lt,tr⟩ := existence
  have ev := markOnePlace ι mark gen v lt
  rw [ev] at tr
  change Transcendental ℚ (∑ i, valueAt ((InfinitePlace.mk ι).embedding α) (input A.columns i)) at tr
  rcases InfinitePlace.embedding_mk_eq ι with h|h
  · simpa only [h] using tr
  · rw [h,ComplexEmbedding.conjugate_coe_eq,scalarValue_conj] at tr
    intro alg
    exact tr (alg.algHom (starRingEnd ℂ).toRatAlgHom)

end
end I4Descenso.Scalar
