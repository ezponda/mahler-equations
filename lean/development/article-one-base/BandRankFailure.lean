import BandLimits
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rank failure supplies nontrivial combinations on common scales. -/
namespace ArticleI.Manuscript
open Finset MvPowerSeries Filter
open scoped Classical Topology

theorem bandRowAnnihilator {I S : Type} [Fintype I] (B : I → MvPowerSeries S K)
    (indices : Set (S →₀ ℕ))
    (rank : Submodule.span K ((fun a i => coeff a (B i)) '' indices) ≠ ⊤) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ a ∈ indices, coeff a (∑ i, c i • B i) = 0 := by
  let W := Submodule.span K ((fun a i => coeff a (B i)) '' indices)
  have nonzero : W.dualAnnihilator ≠ ⊥ := fun h =>
    rank (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨f,hf,fn⟩ := W.dualAnnihilator.ne_bot_iff.mp nonzero
  let b := Pi.basisFun K I
  let c (i : I) := f (b i)
  have expand (v : I → K) : f v = ∑ i, c i * v i := by
    conv_lhs => rw [← b.sum_repr v]
    simp [b,c,Pi.basisFun_repr,smul_eq_mul,mul_comm]
  refine ⟨c,?_,?_⟩
  · intro hc
    apply fn
    apply LinearMap.ext
    intro v
    rw [expand,hc]
    simp
  · intro a ha
    have row : (fun i => coeff a (B i)) ∈ W :=
      Submodule.subset_span ⟨a,ha,rfl⟩
    have annihilate := (Submodule.mem_dualAnnihilator f).mp hf _ row
    rw [expand] at annihilate
    simpa only [map_sum,map_smul,smul_eq_mul] using annihilate

/-- Failure of row spanning at every radius and threshold gives one
unbounded sequence with shrinking radii and nonzero combinations.
All centres at a given step use the same scalar combination. -/
theorem bandFailureSequence {I : Type} [Fintype I] (S : Alphabet) (B : I → RowRing S)
    (J : ℕ) (C : ℝ)
    (failure : ∀ η > (0:ℝ), ∀ L₀ > (1:ℝ), ∃ L ≥ L₀, ∃ centres : Fin J → (S → ℝ),
      Submodule.span K ((fun a i => coeff a (B i)) ''
        {a | L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
          ∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - centres j‖}) ≠ ⊤) :
    ∃ (L : ℕ → ℝ) (centres : ℕ → Fin J → (S → ℝ)) (c : ℕ → I → K),
      Tendsto (fun n => Real.log (L n)) atTop atTop ∧
      (∀ n, 1 < L n) ∧ (∀ n, c n ≠ 0) ∧ ∀ n a, L n ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L n →
        coeff a (∑ i, c n i • B i) ≠ 0 →
          ∃ j, ‖(fun p : S => (a p : ℝ)/Real.log (L n)) - centres n j‖ < 1/((n:ℝ)+1) := by
  have data (n : ℕ) := failure (1/((n:ℝ)+1)) (by positivity)
    (Real.exp ((n:ℝ)+1)) (Real.one_lt_exp_iff.mpr (by positivity))
  choose L large centres rank using data
  have combinations (n : ℕ) := bandRowAnnihilator B _ (rank n)
  choose c nz vanishes using combinations
  refine ⟨L,centres,c,?_,?_,nz,?_⟩
  · apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    have e := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (large n))).mpr (large n)
    linarith
  · exact fun n => (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (large n)
  · intro n a lo hi nonzero
    by_contra absent
    push Not at absent
    exact nonzero (vanishes n a ⟨lo,hi,absent⟩)

/-- Clear all operator rows by one normalized polynomial before
forming the combinations furnished by the rank failure. -/
theorem commonBandDenominator {I : Type} [Fintype I] (S : Alphabet) (B : I → RowRing S)
    (regular : ∀ i, RegularOperator S (B i)) :
    ∃ (D : MvPolynomial S K) (N : I → MvPolynomial S K),
      MvPolynomial.constantCoeff D = 1 ∧
      ∀ c : I → K, (D : RowRing S) * (∑ i, c i • B i) =
        ((∑ i, MvPolynomial.C (c i) * N i : MvPolynomial S K) : RowRing S) := by
  classical
  choose P Q norm identity using regular
  let D := ∏ j, Q j
  let N (i : I) := (∏ j ∈ univ.erase i, Q j)*P i
  have clear (i : I) : (D : RowRing S) * B i = (N i : RowRing S) := by
    have d : D = (∏ j ∈ univ.erase i, Q j) * Q i :=
      (prod_erase_mul univ Q (mem_univ i)).symm
    rw [d,MvPolynomial.coe_mul,mul_assoc,identity i]
    exact (MvPolynomial.coe_mul ..).symm
  refine ⟨D,N,?_,?_⟩
  · simp [D,map_prod,norm]
  · intro c
    rw [mul_sum]
    change (∑ i, (D : RowRing S) * (c i • B i)) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∑ i, MvPolynomial.C (c i) * N i)
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_smul_comm,clear i]
    change c i • (N i : RowRing S) =
      ((MvPolynomial.C (c i) * N i : MvPolynomial S K) : RowRing S)
    conv_rhs => rw [MvPolynomial.coe_mul,MvPolynomial.coe_C]
    exact MvPowerSeries.smul_eq_C_mul _ _

end ArticleI.Manuscript
