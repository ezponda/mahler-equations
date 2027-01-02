import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoSchedule
import ArticleOne.I4DescensoBridge
import ArticleOne.I4DescensoRationalBands
import ArticleOne.I4DescensoCompletion

namespace I4Descenso
open ArticleI ArticleI.Manuscript NumberField Real Filter Mesh
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I]
variable {D p : ℕ} {ρ δ m η : ℝ} {α : K}

/-- The fixed height instance of the long band construction. -/
theorem longSeparation [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (v₀ : InfinitePlace K) (lt : v₀ α < 1)
    {B : ℝ} (bp : 1 < B)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t^B)))
    (P : MvPolynomial I ℤ) (nz : P ≠ 0) (degree : P.totalDegree ≤ D) :
    ∃ v : Place K, mag v α < 1 ∧ 0 < observed (input A.columns) P α v := by
  obtain ⟨C,ε,T₀,ep,step⟩ := schedule hs h dp A growth ne v₀ lt
  have hp := h.bounds.1
  have hm : η ≤ 4 := by
    obtain ⟨a,b,c,_,d,_,f⟩ := h.bounds
    linarith
  obtain ⟨_,T,U,L,_,ready⟩ := (Bands.fixedHeight
    (fun t u => A.bandRank (logBand S t u)) B T₀ (heightZ P) D C hp hm ep bp rank).exists
  obtain ⟨v,hv,sep⟩ := step T U _ L ready P nz degree le_rfl
  exact ⟨v,hv,(pow_pos (mag_pos v ne) _).trans sep⟩

theorem shortMeasure [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (v₀ : InfinitePlace K) (lt : v₀ α < 1)
    {c : ℝ} (cp : 0 < c)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t+c))) :
    ∀ᶠ H : ℝ in atTop, ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D → heightZ P ≤ H →
      ∃ v : Place K, mag v α < 1 ∧
        exp (-(H^Bands.exponent η ρ D)) < observed (input A.columns) P α v := by
  obtain ⟨C,ε,T₀,ep,step⟩ := schedule hs h dp A growth ne v₀ lt
  let V := (Finset.univ : Finset (InfinitePlace K)).disjSum (contracting α ne)
  let M := 1 + ∑ v ∈ V, |log (mag v α)|
  have mp : 0 < M := by
    unfold M
    have := Finset.sum_nonneg (s := V) (fun v _ => abs_nonneg (log (mag v α)))
    linarith
  have bound (v : Place K) (hv : mag v α < 1) : -log (mag v α) ≤ M := by
    have mem : v ∈ V := by
      cases v with
      | inl v => exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
      | inr v => exact Finset.inr_mem_disjSum.mpr ((memContracting ne v).mpr hv)
    have le := Finset.single_le_sum (f := fun v => |log (mag v α)|)
      (fun v _ => abs_nonneg _) mem
    exact (neg_le_abs _).trans (le.trans (by unfold M; linarith))
  have hp := h.bounds.1
  have hm : η ≤ 4 := by
    obtain ⟨a,b,c,_,d,_,f⟩ := h.bounds
    linarith
  filter_upwards [Bands.shortBands (D := D) (fun t u => A.bandRank (logBand S t u))
    c T₀ ρ M C dp hp hm ep cp h.positive mp rank] with H data
  intro P nz degree height
  obtain ⟨T,U,L,ready,room⟩ := data
  obtain ⟨v,hv,sep⟩ := step T U H L ready P nz degree height
  exact ⟨v,hv,(Bands.measure (mag_pos v ne) (bound v hv) room).trans sep⟩

theorem parametersExist (l D : ℕ) (many : 2 ≤ l) :
    ∃ ρ δ m η : ℝ, Parameters l D ρ δ m η := by
  obtain ⟨ρ,δ,m,η,pos,up,de,me,wi⟩ := Bands.admissibleParameters l D
  exact ⟨ρ,δ,m,η,many,pos,up,de,me,wi⟩

def contractingList (α : K) (ne : α ≠ 0) : Finset (Place K) :=
  ((Finset.univ : Finset (InfinitePlace K)).disjSum (contracting α ne)).filter (fun v => mag v α < 1)

theorem memContractingList (ne : α ≠ 0) (v : Place K) :
    v ∈ contractingList α ne ↔ mag v α < 1 := by
  rw [contractingList,Finset.mem_filter]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  cases v with
  | inl v => exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
  | inr v => exact Finset.inr_mem_disjSum.mpr ((memContracting ne v).mpr hv)

def completedValue (Y : I → PS) (α : K) (v : Place K) (i : I) : completion K v :=
  valueAt (completionEmbedding v α) (Y i)

omit [Fintype I] [Nonempty I] in
theorem observed_eq (Y : I → PS) (P : MvPolynomial I ℤ) (α : K) (v : Place K) :
    observed Y P α v = ‖MvPolynomial.aeval (completedValue Y α v) (ratPoly P)‖ := by
  cases v <;> rfl

theorem bandIndependence [ExternalInput.Evertse] (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : InfinitePlace K) (lt : v₀ α < 1)
    {B : ℝ} (bp : 1 < B)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t^B))) :
    ∃ v : Place K, mag v α < 1 ∧
      (let _ := (completionEmbedding v).toAlgebra
       AlgebraicIndependent K (completedValue (input A.columns) α v)) := by
  let V := {v // v ∈ contractingList α ne}
  obtain ⟨v,hv⟩ := Relations.embedded (V := V) K (fun v => completionEmbedding v.val)
    (fun v => completedValue (input A.columns) α v.val) (by
      intro P nz
      obtain ⟨ρ,δ,m,η,h⟩ := parametersExist S.card (P.totalDegree+1) many
      obtain ⟨v,hv,sep⟩ := longSeparation hs h (Nat.succ_pos _) A growth ne v₀ lt bp rank
        P nz (Nat.le_succ _)
      refine ⟨⟨v,(memContractingList ne v).mpr hv⟩,?_⟩
      rw [observed_eq] at sep
      exact norm_pos_iff.mp sep)
  exact ⟨v.val,(memContractingList ne v.val).mp v.property,hv⟩

omit [Nonempty I] in
theorem Data.rationalBandRank (A : Data S I) (hs : PrimeSet S)
    (weights : RationalBands.representedWeights S hs A.kind A.c) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, A.bandRank (logBand S T (T+c)) :=
  RationalBands.typedRank S hs A.kind A.c weights

omit [Nonempty I] in
theorem Data.rationalLongBandRank (A : Data S I) (hs : PrimeSet S)
    (weights : RationalBands.representedWeights S hs A.kind A.c)
    {B : ℝ} (bp : 1 < B) :
    ∀ᶠ T : ℝ in atTop, A.bandRank (logBand S T (T^B)) :=
  RationalBands.typedLongRank S hs A.kind A.c weights bp

theorem rationalBandIndependence [ExternalInput.Evertse] (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : InfinitePlace K) (lt : v₀ α < 1)
    (weights : RationalBands.representedWeights S hs A.kind A.c) :
    ∃ v : Place K, mag v α < 1 ∧
      (let _ := (completionEmbedding v).toAlgebra
       AlgebraicIndependent K (completedValue (input A.columns) α v)) :=
  bandIndependence hs many A growth ne v₀ lt (B := 2) (by norm_num)
    (A.rationalLongBandRank hs weights (by norm_num))

end
end I4Descenso
