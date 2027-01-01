import AtomBandInverse
import WindowCandidateSlots

/-! Common-scale matrices and inverse weights for the selected seed slots. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet}

set_option maxHeartbeats 4000000 in
/-- Each ordered slot uses the fibre of its seed label. Repeated seed
labels are allowed and their candidate centres are still separated.
At all eligible scales the resulting rational matrices have polynomial
inverse bounds, with the exponent fixed in advance. -/
theorem labelledBandMatrices (hs : PrimeSet S) (Q : MvPolynomial S ℚ)
    (unit : MvPolynomial.constantCoeff (rationalOp Q) = 1)
    {I J : Type} [Fintype I] [Fintype J] (label : I → IntegralSeedLabel)
    (slot : J → IntegralSeedLabel) (B : I → RowRing S) (b : I → S →₀ ℕ)
    (den : ∀ i, (rationalOp Q : RowRing S) * B i = (rayMonomial S (b i) : MvPolynomial S K))
    (indep : ∀ l : IntegralSeedLabel,
      LinearIndependent K (fun i : {i // label i = l} => (rayOperators S).mkQ (B i.val)))
    (F stride : ℕ) :
    let V (j : J) := Fin (Fintype.card {i // label i = slot j})
    let col (j : J) : V j ≃ {i // label i = slot j} := Fintype.equivFin _ |>.symm
    ∃ (C η L₀ : ℝ) (k : ℕ), 1 < C ∧ 0 < η ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, ∀ centres : Finset (S → ℝ), centres.card ≤ F →
      ∀ w : ℕ, 2 ≤ w → C*L ≤ (w:ℝ)^stride →
      ∃ (a : ∀ j : J, V j → S →₀ ℕ) (A : ∀ j : J, Matrix (V j) (V j) ℚ),
        (∀ j v, L ≤ (index S (a j v) : ℝ) ∧ (index S (a j v) : ℝ) ≤ C*L ∧
          ∀ c ∈ centres, η ≤ ‖(fun p : S => (a j v p : ℝ)/Real.log L) - c‖) ∧
        (∀ j k, j ≠ k → ∀ v w, η ≤ ‖(fun p : S => (a j v p : ℝ)/Real.log L) -
          (fun p : S => (a k w p : ℝ)/Real.log L)‖) ∧
        (∀ j v t, algebraMap ℚ K (A j v t) = MvPowerSeries.coeff (a j v) (B (col j t).val)) ∧
        (∀ j, (A j).det ≠ 0) ∧
        (∀ j v t, |((A j)⁻¹) v t| ≤ (w:ℚ)^k) := by
  let V (j : J) := Fin (Fintype.card {i // label i = slot j})
  let col (j : J) : V j ≃ {i // label i = slot j} := (Fintype.equivFin _).symm
  let R (j : J) (i : {i // label i = slot j}) := B i.val
  obtain ⟨C,η,L₀,cC,eη,zL,get⟩ :=
    bandChooseAllSlotBases S hs (fun j => {i // label i = slot j}) R
      (fun j i => ⟨rayMonomial S (b i.val),rationalOp Q,unit,den i.val⟩)
      (fun j => indep (slot j)) F
  choose e getMatrix using fun j : J => @atomBandUniformInverses S hs Q unit stride (V j) inferInstance (instDecidableEqFin _)
  let k := ∑ j : J, e j
  refine ⟨C,η,L₀,k,cC,eη,zL,?_⟩
  intro L lL centres cardinal w hw radius
  obtain ⟨a,pos,lin,_,distance⟩ := get L lL centres cardinal
  have cap (j : J) (v : V j) : index S (a j v) ≤ w^stride := by
    have bd := (pos j v).2.1.trans radius
    exact_mod_cast bd
  have ind (j : J) : LinearIndependent K
      (fun v t => MvPowerSeries.coeff (a j v) (B (col j t).val)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w h
    apply Fintype.linearIndependent_iff.mp (lin j) w
    funext i
    have hi := congrFun h ((col j).symm i)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Equiv.apply_symm_apply] at hi ⊢
    exact hi
  have make (j : J) := (getMatrix j w hw).choose_spec.2.2
    (fun t => B (col j t).val) (a j) (fun t => b (col j t).val)
    (fun t => den (col j t).val) (cap j) (ind j)
  choose A entry det bound using make
  refine ⟨a,A,pos,distance,entry,det,fun j v t => (bound j v t).trans ?_⟩
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega))
    (single_le_sum (fun j _ => Nat.zero_le (e j)) (mem_univ j))

end ArticleI.Manuscript
