import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMainPlace
import CandidateI.PrincipalNotation

/-!
# Corollary `singleorbit`, first assertion: one place for all lists when no complex image contracts

Article I, Corollary 17.3 (label `singleorbit`): the conclusion of Theorem 2.1(c) holds for every nonzero
algebraic `α` with a contracting place, finite or infinite. The stable proof of Theorem 2.1(c)
(`I4Base.Operators.onePlace`) starts from a contracting infinite place `v₀`. That place is used only at the
end of the degree descent, where a nonzero integer `c` has `|c|_{v₀} ≥ 1`. Here `v₀` is any place, and this
step is replaced, as in the printed proof, by `|c|_{v₀} ≥ |c|^{-[E:ℚ]}` together with the bound of the descent
for `log |c|`. The other steps are those of the stable proof.
-/

set_option autoImplicit false

namespace CandidateI.OnePlace
open ArticleI ArticleI.Manuscript I4Base.Operators I4Descenso NumberField Real Filter Mesh
open scoped Classical
noncomputable section

/-- The degree descent (`ArticleI.R2D1.noSimultaneousSmallValues`) with a hypothesis on the integers that
occur, in place of the exact value of an integer at `v₀`. -/
theorem noSimultaneousSmallValues {ι V : Type*} (v₀ : V) (D : ℕ)
    (value : V → MvPolynomial ι ℤ → ℝ)
    (ρ : V → ℝ) (positive : ∀ v, 0 < ρ v) (contracting : ∀ v, ρ v < 1)
    (height : MvPolynomial ι ℤ → ℝ) (budget charge : ℕ → ℝ) (entry exit : ℕ → ℕ)
    (integer : ∀ j < D, ∀ c : ℤ, c ≠ 0 → height (MvPolynomial.C c) ≤ budget j →
      ρ v₀ ^ entry j < value v₀ (MvPolynomial.C c))
    (cost : ∀ j < D, budget j + charge j ≤ budget (j + 1))
    (spacing : ∀ j < D, entry (j + 1) ≤ exit j)
    (step : ∀ j < D, ∀ P : MvPolynomial ι ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      height P ≤ budget j → (∀ v, value v P ≤ ρ v ^ entry j) →
      ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.totalDegree < P.totalDegree ∧
        height Q ≤ height P + charge j ∧ ∀ v, value v Q ≤ ρ v ^ exit j)
    (P : MvPolynomial ι ℤ) (nonzero : P ≠ 0) (degree : P.totalDegree < D)
    (size : height P ≤ budget 0) : ∃ v, ρ v ^ entry 0 < value v P := by
  have descend (n : ℕ) : ∀ j (P : MvPolynomial ι ℤ), P.totalDegree = n →
      j + n < D → P ≠ 0 → height P ≤ budget j → (∀ v, value v P ≤ ρ v ^ entry j) → False := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro j P deg rooms nz size small
      by_cases zero : n = 0
      · have pc : P = MvPolynomial.C (P.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (deg.trans zero)
        have nc : P.coeff 0 ≠ 0 := by
          intro eq
          apply nz
          rw [pc, eq, map_zero]
        have limit := small v₀
        rw [pc] at limit size
        exact (integer j (by omega) _ nc size).not_ge limit
      · have next : j < D := by omega
        obtain ⟨Q, qnz, qdeg, qsize, qsmall⟩ := step j next P (by omega) (by omega) size small
        apply smaller Q.totalDegree (by omega) (j + 1) Q rfl (by omega) qnz
        · exact qsize.trans ((add_le_add size le_rfl).trans (cost j next))
        · intro v
          exact (qsmall v).trans
            (pow_le_pow_of_le_one (positive v).le (contracting v).le (spacing j next))
  by_contra! h
  exact descend P.totalDegree 0 P rfl (by omega) nonzero size h

section Descent
variable {K : Type} [Field K] [NumberField K] {α : K}
  {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

omit [Fintype I] [Nonempty I] in
/-- The value of an integer constant at a place. -/
theorem observed_int (Y : I → PS) (c : ℤ) (v : Place K) :
    observed Y (MvPolynomial.C c) α v = mag v (c : K) := by
  rw [observed_eq, ← norm_completionEmbedding, map_intCast]
  simp [ratPoly]

/-- A nonzero integer is not small at any place: `|c|_v ≥ |c|^{-[K:ℚ]}`. -/
theorem int_lower (v : Place K) (c : ℤ) (nz : c ≠ 0) :
    exp (-((Module.finrank ℚ K : ℝ) * log |(c : ℝ)|)) ≤ mag v (c : K) := by
  have one : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs nz
  have dn : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  cases v with
  | inl v =>
    have e : mag (.inl v) (c : K) = |(c : ℝ)| := by
      change v (c : K) = _
      rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    rw [e]
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg dn (log_nonneg one)))).trans one
  | inr v =>
    have pos : 0 < c.natAbs := Int.natAbs_pos.mpr nz
    have e : mag (.inr v) (c : K) = v ((c.natAbs : ℕ) : K) := by
      change v (c : K) = _
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        rw [Int.cast_neg, map_neg_eq_map]
        simp
    rw [e]
    refine le_trans (le_of_eq ?_) ((I4Contacto.finitePlaceNatBounds v c.natAbs).2 pos)
    have cast : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [cast, exp_neg, ← log_pow, exp_log (pow_pos (by linarith) _)]

omit [Fintype I] [Nonempty I] in
theorem log_le_heightZ (c : ℤ) (nz : c ≠ 0) :
    log |(c : ℝ)| ≤ heightZ (MvPolynomial.C c : MvPolynomial I ℤ) := by
  have pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  refine log_le_log pos (le_trans ?_ (le_max_right _ _))
  have co : (MvPolynomial.C c : MvPolynomial I ℤ).coeff 0 = c := MvPolynomial.coeff_zero_C c
  have mem : (0 : I →₀ ℕ) ∈ (MvPolynomial.C c : MvPolynomial I ℤ).support := by
    rw [MvPolynomial.mem_support_iff, co]
    exact nz
  have le := Finset.le_sup (f := fun a => ((MvPolynomial.C c : MvPolynomial I ℤ).coeff a).natAbs) mem
  have cast : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [co] at le
  rw [← cast]
  exact_mod_cast (show c.natAbs ≤ sizeZ (MvPolynomial.C c : MvPolynomial I ℤ) from le)

/-- `I4Descenso.schedule` with any contracting place `v₀`, for polynomials of degree less than `D`. -/
theorem schedule [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (v₀ : Place K) (lt : mag v₀ α < 1) :
    ∃ (C : ℕ) (ε T₀ : ℝ), 0 < ε ∧
    ∀ (T U : ℕ → ℝ) (B L : ℝ),
      (∀ j < D, T₀ ≤ T j ∧ A.bandRank (logBand S (T j) (U j)) ∧
        η*T j = 4*U (j+1) ∧ 2 ≤ U (j+1) ∧ C*U j ≤ L ∧ B+j*L ≤ ε*(exp (η*T j)-1)) →
      ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree < D → heightZ P ≤ B →
        ∃ v : Place K, mag v α < 1 ∧ mag v α^entryAt ρ (U 0) < observed (input A.columns) P α v := by
  obtain ⟨_,_,C,ε,pos,step⟩ := onestep hs h dp A growth ne ⟨v₀,lt⟩
  obtain ⟨T₀,pick⟩ := eventually_atTop.1 step
  -- the exponent `lam` of `α` at `v₀` and the degree `d` of the field
  let lam := -log (mag v₀ α)
  have lamPos : 0 < lam := neg_pos.mpr (log_neg (mag_pos v₀ ne) lt)
  let d : ℝ := Module.finrank ℚ K
  have dPos : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  let ε' := min ε (lam/d)
  have pos' : 0 < ε' := lt_min pos (div_pos lamPos dPos)
  refine ⟨C,ε',T₀,pos',?_⟩
  intro T U B L data P nz deg size
  let V := {v : Place K // mag v α < 1}
  let v : V := ⟨v₀,lt⟩
  let val := fun (w : V) (P : MvPolynomial I ℤ) => observed (input A.columns) P α w.val
  let entry := fun j => entryAt ρ (U j)
  have ep (j) (_ : j ≤ D) : 0 < entry j := Nat.ceil_pos.mpr (by positivity)
  have integer : ∀ j < D, ∀ c : ℤ, c ≠ 0 → heightZ (MvPolynomial.C c : MvPolynomial I ℤ) ≤ B+j*L →
      (mag v.val α) ^ entry j < val v (MvPolynomial.C c) := by
    intro j hj c nc hc
    obtain ⟨large,rank,recurrence,next,loss,budget⟩ := data j hj
    -- a frequency in the band, so that `T j ≤ U j`
    obtain ⟨Q,band,_⟩ := pick (T j) large (U j) rank (MvPolynomial.X (Classical.arbitrary I))
      (by rw [MvPolynomial.totalDegree_X]; exact one_pos) (by rw [MvPolynomial.totalDegree_X]; exact dp)
    obtain ⟨qp,_,low,hi⟩ := band
    have uNonneg : 0 ≤ U j := (log_nonneg (by exact_mod_cast qp)).trans hi
    have hη : η < 1 := by linarith [h.bounds.1,h.bounds.2.1,h.bounds.2.2.1,h.bounds.2.2.2.2.1,h.bounds.2.2.2.2.2.2]
    have hTU : η*T j ≤ U j := by
      have tu := low.trans hi
      rcases le_total 0 (T j) with t0|t0
      · exact (mul_le_of_le_one_left t0 hη.le).trans tu
      · exact (mul_nonpos_of_nonneg_of_nonpos h.bounds.1.le t0).trans uNonneg
    have small : log |(c:ℝ)| < (lam/d) * exp (U j) := by
      have a := (log_le_heightZ (I := I) c nc).trans (hc.trans budget)
      have b : ε'*(exp (η*T j)-1) < ε'*exp (U j) :=
        mul_lt_mul_of_pos_left (by linarith [exp_le_exp.mpr hTU]) pos'
      exact (a.trans_lt b).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le)
    have eSize : exp (U j) ≤ entry j := by
      have b := Nat.le_ceil (4*exp ((1+ρ)*U j))
      have e : exp (U j) ≤ exp ((1+ρ)*U j) :=
        exp_le_exp.mpr (by nlinarith [mul_nonneg h.positive.le uNonneg])
      refine le_trans ?_ b
      linarith [exp_pos ((1+ρ)*U j)]
    have key : d * log |(c:ℝ)| < lam * entry j := by
      have a := mul_lt_mul_of_pos_left small dPos
      have b : d * ((lam/d) * exp (U j)) = lam * exp (U j) := by field_simp
      rw [b] at a
      exact a.trans_le (mul_le_mul_of_nonneg_left eSize lamPos.le)
    change (mag v₀ α) ^ entry j < observed _ _ α v₀
    rw [observed_int]
    refine lt_of_lt_of_le ?_ (int_lower v₀ c nc)
    rw [← exp_log (mag_pos v₀ ne),← exp_nat_mul,exp_lt_exp]
    have : (entry j:ℝ) * log (mag v₀ α) = -(lam * entry j) := by simp only [lam]; ring
    rw [this]
    exact neg_lt_neg key
  suffices done : ∃ w : V, (mag w.val α)^entry 0 < val w P by
    obtain ⟨w,good⟩ := done
    exact ⟨w.val,w.property,good⟩
  refine noSimultaneousSmallValues v D val (fun w => mag w.val α)
    (fun w => mag_pos _ ne) (fun w => w.property)
    heightZ (fun j => B+j*L) (fun _ => L) entry (fun j => entry (j+1)) integer
    (by intros; push_cast; exact le_of_eq (by ring)) (fun _ _ => le_rfl) ?_
    P nz deg (by simpa using size)
  intro j hj R hr hd sz small
  obtain ⟨large,rank,recurrence,next,loss,budget⟩ := data j hj
  obtain ⟨Q,band,M,u,up,high,_,_,_,d',_,_,_,R',_,nz',drop,cost,move⟩ :=
    pick (T j) large (U j) rank R hr hd
  obtain ⟨qp,_,low,hi⟩ := band
  have pq : (0:ℝ) < Q := by exact_mod_cast qp
  have upper : 2*(u*Q) ≤ entry j := by
    have e : (Q:ℝ)^ρ*Q ≤ exp ((1+ρ)*U j) := by
      rw [rpow_def_of_pos pq,mul_comm (log _) ρ]
      apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (by linarith [h.positive] : 0 ≤ 1+ρ)))
      rw [add_mul,one_mul,exp_add,exp_log pq,mul_comm]
    have b := Nat.le_ceil (4*exp ((1+ρ)*U j))
    exact_mod_cast (show (2:ℝ)*(u* (Q:ℝ)) ≤ entry j by
      unfold entry entryAt; nlinarith [mul_le_mul_of_nonneg_right high pq.le])
  have lower : exp (η*T j)-1 ≤ widthAt η Q := by
    have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_left low h.bounds.1.le)
    rw [widthAt,rpow_def_of_pos pq,mul_comm (log _) η]
    linarith [Nat.lt_floor_add_one (exp (η*log Q))]
  have exitSize : (entry (j+1):ℝ) ≤ (widthAt η Q:ℝ)/2 := by
    have b := nextBand recurrence (show ρ ≤ 1 by linarith [h.bounds.2.2.2.2.2.2]) next
    unfold entry entryAt
    linarith
  refine ⟨R',nz',by omega,cost.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans loss)),?_⟩
  have out := move (sz.trans (budget.trans ((mul_le_mul_of_nonneg_left lower pos'.le).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))) (fun w hw =>
    (small ⟨w,hw⟩).trans (pow_le_pow_of_le_one (mag_pos w ne).le hw.le upper))
  intro w
  refine (out w.val w.property).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (mag_pos _ ne) w.property.le exitSize

/-- `I4Descenso.longSeparation` with any contracting place `v₀`. -/
theorem longSeparation [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (v₀ : Place K) (lt : mag v₀ α < 1)
    {B : ℝ} (bp : 1 < B)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t^B)))
    (P : MvPolynomial I ℤ) (nz : P ≠ 0) (degree : P.totalDegree < D) :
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

/-- `I4Descenso.rationalBandIndependence` with any contracting place `v₀`. -/
theorem rationalBandIndependence [ExternalInput.Evertse] (hs : PrimeSet S) (many : 2 ≤ S.card)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : Place K) (lt : mag v₀ α < 1)
    (weights : RationalBands.representedWeights S hs A.kind A.c) :
    ∃ v : Place K, mag v α < 1 ∧
      (let _ := (completionEmbedding v).toAlgebra
       AlgebraicIndependent K (completedValue (input A.columns) α v)) := by
  have rank := A.rationalLongBandRank hs weights (B := 2) (by norm_num)
  let V := {v // v ∈ contractingList α ne}
  obtain ⟨v,hv⟩ := Relations.embedded (V := V) K (fun v => completionEmbedding v.val)
    (fun v => completedValue (input A.columns) α v.val) (by
      intro P nz
      obtain ⟨ρ,δ,m,η,h⟩ := parametersExist S.card (P.totalDegree+1) many
      obtain ⟨v,hv,sep⟩ := longSeparation hs h (Nat.succ_pos _) A growth ne v₀ lt (by norm_num) rank
        P nz (Nat.lt_succ_self _)
      refine ⟨⟨v,(memContractingList ne v).mpr hv⟩,?_⟩
      rw [observed_eq] at sep
      exact norm_pos_iff.mp sep)
  exact ⟨v.val,(memContractingList ne v.val).mp v.property,hv⟩

end Descent

section Rank
variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- `I4Descenso.commonPlace` with any contracting place `v₀`. -/
theorem commonPlace [ExternalInput.Evertse] (r : PlaceRealization K₀) (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : Place K₀) (initial : mag v₀ α < 1)
    (σ : (v : Place K₀) → ArticleI.K →+* evaluationField v)
    (restriction : ∀ v, (σ v).comp j = (r.inclusion v).comp (completionEmbedding v))
    (models : AuxiliarySupply) :
    ∃ v : Place K₀, mag v α < 1 ∧
      ∀ (I : Type) [Fintype I], Specialization.IndependenceFor (σ v) (j α) I := by
  let V := {v // v ∈ contractingList α ne}
  by_contra no
  have failure (w : V) : ∃ (I : Type) (_ : Fintype I) (f : I → Series),
      (∀ i, f i ∈ I4Descenso.operatorSeries) ∧ LinearIndependent ArticleI.K (fun i => cl (f i)) ∧
      ¬ Specialization.IndependentAt (σ w.val)
        (fun i => Specialization.value (σ w.val) (f i) (σ w.val (j α))) := by
    by_contra success
    apply no
    refine ⟨w.val, (memContractingList ne w.val).mp w.property, ?_⟩
    intro I inst f mem li
    by_contra notIndependent
    exact success ⟨I,inst,f,mem,li,notIndependent⟩
  choose L inst f mem li dep using failure
  let _ : ∀ v, Fintype (L v) := inst
  let X := Σ v : V, L v
  let family : X → Series := fun x => f x.1 x.2
  obtain ⟨A⟩ := models X family (fun x => mem x.1 x.2)
  have contradict (v : Place K₀) (lt : mag v α < 1)
      (ai : let _ := charZero_of_injective_ringHom (σ v).injective
            AlgebraicIndependent ℚ (fun i => Specialization.value (σ v) (embeddedInput A.data i)
              (σ v (j α)))) : False := by
    let w : V := ⟨v,(memContractingList ne v).mpr lt⟩
    exact dep w (Specialization.auxiliaryAt (σ v) (f w) (embeddedInput A.data)
      (mem w) A.solution (li w) (fun i => A.spans ⟨w,i⟩) (j α)
        ((norm_evaluationPoint r (restriction v) α).trans_lt lt) ai)
  rcases isEmpty_or_nonempty A.J with empty|nonempty
  · have _ := charZero_of_injective_ringHom (σ v₀).injective
    exact contradict v₀ initial
      (algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ (evaluationField v₀)).injective)
  · obtain ⟨v,lt,ind⟩ := rationalBandIndependence A.prime A.many A.data A.growth
      ne v₀ initial A.rational
    exact contradict v lt (rationalIndependenceInEvaluationField r A (restriction v) α lt ind)

/-- `I4Base.Operators.onePlace` with any contracting place `v₀`. -/
theorem onePlace [ExternalInput.Evertse] (r : PlaceRealization K₀) (j : K₀ →+* ArticleI.K) (α : K₀) (nz : α ≠ 0)
    (v₀ : Place K₀) (initial : mag v₀ α < 1)
    (σ : (v : Place K₀) → ArticleI.K →+* evaluationField v)
    (restrict : ∀ v, (σ v).comp j = (r.inclusion v).comp (completionEmbedding v)) :
    ∃ v : Place K₀, mag v α < 1 ∧
      ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (A : I → L → RowRing S), (∀ i h, RegularOperator S (A i h)) →
          let _ := (σ v).toAlgebra
          let y := fun i => Specialization.value (σ v) (action hs (A i)) (σ v (j α))
          Algebra.trdeg ArticleI.K (IntermediateField.adjoin ArticleI.K (Set.range y)) =
              (classRank A : Cardinal) ∧
            RingHom.ker (MvPolynomial.aeval y :
                MvPolynomial I ArticleI.K →ₐ[ArticleI.K] evaluationField v).toRingHom =
              Ideal.span (embeddedGenerators (σ v) A y) := by
  obtain ⟨v,lt,ind⟩ := commonPlace r j α nz v₀ initial σ restrict auxiliarySupply
  refine ⟨v,lt,?_⟩
  intro S hs L I inst A reg
  exact rankAtEmbedding (σ v) hs A reg (j α) ((norm_evaluationPoint r (restrict v) α).trans_lt lt) ind

/-- **Corollary 17.3** (A single orbit; label `singleorbit`), first assertion, with Theorem 2.1(c): for every
nonzero algebraic `α` with a contracting place there is one contracting place at which the rank and the
ideal are as in Theorem 2.1 for every finite list of symbols. `r` is the realization of `ℚ(α)` at every
place, and `σ v` is the embedding of `K` at `v` that extends it. The place `v` is chosen before `S` and the
list. The contracting place `v₀` of the hypothesis can be finite, and no condition is made on the
complex conjugates of `α`. -/
theorem onePlace_printed [ExternalInput.Evertse] (α : ArticleI.K) (nz : α ≠ 0)
    (r : PlaceRealization (IntermediateField.adjoin ℚ {α}))
    (σ : (v : Place (IntermediateField.adjoin ℚ {α})) → ArticleI.K →+* evaluationField v)
    (extends_r : ∀ v (x : IntermediateField.adjoin ℚ {α}),
      σ v (x : ArticleI.K) = r.inclusion v (completionEmbedding v x))
    (v₀ : Place (IntermediateField.adjoin ℚ {α})) (lt : ‖σ v₀ α‖ < 1) :
    ∃ v : Place (IntermediateField.adjoin ℚ {α}), ‖σ v α‖ < 1 ∧
      ∀ (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (B : I → L → RowRing S), (∀ i j, RegularOperator S (B i j)) →
        let _ := (σ v).toAlgebra
        ∃ y : I → evaluationField v,
          (∀ i, I4Contacto.Absolute (σ v) (σ v α) (action hS (B i)) (y i)) ∧
          Algebra.trdeg ArticleI.K (IntermediateField.adjoin ArticleI.K (Set.range y)) =
            (I4Base.Operators.classRank B : Cardinal) ∧
          RingHom.ker (MvPolynomial.aeval y :
              MvPolynomial I ArticleI.K →ₐ[ArticleI.K] evaluationField v).toRingHom =
            Ideal.span (Thin.Final.idealForms B α) := by
  have restrict (v) : (σ v).comp (pointInclusion α) =
      (r.inclusion v).comp (completionEmbedding v) := RingHom.ext (extends_r v)
  obtain ⟨v, small, ind⟩ := commonPlace r (pointInclusion α) (pointGenerator α)
    (fun z => nz (congrArg Subtype.val z)) v₀
    ((norm_evaluationPoint r (restrict v₀) _).symm.trans_lt lt) σ restrict auxiliarySupply
  have small' : ‖σ v α‖ < 1 := (norm_evaluationPoint r (restrict v) _).trans_lt small
  exact ⟨v, small', fun S hS L I _ B reg => ⟨_, Thin.Final.values_exist hS B reg (σ v) small',
    PrincipalNotation.symbolForm hS (σ v) B reg (Specialization.rankAndIdeal (σ v) _
      (fun i => ⟨S, I4Base.Operators.solutions hS B reg i⟩) α small' ind)⟩⟩

end Rank
end
end CandidateI.OnePlace
