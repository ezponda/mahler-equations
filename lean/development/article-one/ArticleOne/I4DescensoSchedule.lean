import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoOneStepFull
import ArticleOne.I4DescensoScale
namespace I4Descenso
open ArticleI ArticleI.Manuscript ArticleI.R2D1 NumberField Real Mesh Filter
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {α : K}
  {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

def entryAt (ρ U : ℝ) := ⌈4*exp ((1+ρ)*U)⌉₊

theorem schedule [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (v₀ : InfinitePlace K) (lt : v₀ α < 1) :
    ∃ (C : ℕ) (ε T₀ : ℝ), 0 < ε ∧
    ∀ (T U : ℕ → ℝ) (B L : ℝ),
      (∀ j < D, T₀ ≤ T j ∧ A.bandRank (logBand S (T j) (U j)) ∧
        η*T j = 4*U (j+1) ∧ 2 ≤ U (j+1) ∧ C*U j ≤ L ∧ B+j*L ≤ ε*(exp (η*T j)-1)) →
      ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D → heightZ P ≤ B →
        ∃ v : Place K, mag v α < 1 ∧ mag v α^entryAt ρ (U 0) < observed (input A.columns) P α v := by
  obtain ⟨_,_,C,ε,pos,step⟩ := onestep hs h dp A growth ne ⟨.inl v₀,lt⟩
  obtain ⟨T₀,pick⟩ := eventually_atTop.1 step
  refine ⟨C,ε,T₀,pos,?_⟩
  intro T U B L data P nz deg size
  let V := {v : Place K // mag v α < 1}
  let v : V := ⟨.inl v₀,lt⟩
  let val := fun (w : V) (P : MvPolynomial I ℤ) => observed (input A.columns) P α w.val
  let entry := fun j => entryAt ρ (U j)
  have integer (c : ℤ) : val v (MvPolynomial.C c) = |(c:ℝ)| := by
    simp [val,v,observed,polyVal,ratPoly]
  have ep (j) (_ : j ≤ D) : 0 < entry j := Nat.ceil_pos.mpr (by positivity)
  suffices done : ∃ w : V, (mag w.val α)^entry 0 < val w P by
    obtain ⟨w,good⟩ := done
    exact ⟨w.val,w.property,good⟩
  refine noSimultaneousSmallValues v D val integer (fun w => mag w.val α)
    (fun w => mag_pos _ ne) (fun w => w.property)
    heightZ (fun j => B+j*L) (fun _ => L) entry (fun j => entry (j+1)) ep
    (by intros; push_cast; exact le_of_eq (by ring)) (fun _ _ => le_rfl) ?_
    P nz deg (by simpa using size)
  intro j hj R hr hd sz small
  obtain ⟨large,rank,recurrence,next,loss,budget⟩ := data j hj
  obtain ⟨Q,band,M,u,up,high,_,_,_,d,_,_,_,R',_,nz',drop,cost,move⟩ :=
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
  have out := move (sz.trans (budget.trans (mul_le_mul_of_nonneg_left lower pos.le))) (fun w hw =>
    (small ⟨w,hw⟩).trans (pow_le_pow_of_le_one (mag_pos w ne).le hw.le upper))
  intro w
  refine (out w.val w.property).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (mag_pos _ ne) w.property.le exitSize
end
end I4Descenso
