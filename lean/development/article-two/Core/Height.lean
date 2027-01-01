import Core.Rows109
noncomputable section
namespace II109
open Finset Real II105 II108 MvPolynomial Filter
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem height : Height43 K := by
  intro U T β fmt P _ hu E₀ h₀
  obtain ⟨S,c,L,r,hc,hl,size,fr⟩ := rows fmt
  obtain ⟨F,n,ini⟩ := start P
  let G := IntermediateField.adjoin ℚ (↑(S ∪ F) : Set K)
  haveI : FiniteDimensional ℚ G := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := ℚ) x)
  let E := E₀ ⊔ G
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField E := NumberField.mk
  have sub : ∀ x ∈ S ∪ F, x ∈ E := fun x h =>
    (show G ≤ E from le_sup_right) (IntermediateField.subset_adjoin ℚ _ h)
  obtain ⟨A,ha,a⟩ := fr E fun x h => sub x (mem_union_left _ h)
  obtain ⟨d,hd,B,b,w⟩ := ini E fun x h => sub x (mem_union_right _ h)
  let W := c+c*c*A
  let D := 1+B+n*W
  have cp : 0 ≤ c := by linarith
  have wp : 0 ≤ W := by unfold W;positivity
  have bp := b.1
  have nw : 0 ≤ (n:ℝ)*W := by positivity
  have dp : 1 ≤ D := by unfold D;linarith
  have u : (1:ℝ) ≤ P.totalDegree := by exact_mod_cast hu
  have le : n*W ≤ D*P.totalDegree :=
    le_trans (by unfold D;linarith : (n:ℝ)*W ≤ D) (le_mul_of_one_le_right (by linarith) u)
  let H := cost D L P.totalDegree (r+r)
  have iter (k : ℕ) : ∃ z : K, z ≠ 0 ∧ Words E n (exp (H k)) (T.push P k * C z) := by
    induction k with
    | zero =>
      refine ⟨d,hd,?_⟩
      rw [Tower.push]
      apply w.mono
      simp only [H,cost,range_zero,sum_empty,mul_zero,add_zero,mul_one]
      have db : B ≤ D := by unfold D;linarith
      linarith [add_one_le_exp D]
    | succ k ih =>
      obtain ⟨z,hz,g⟩ := ih
      let X := ((k:ℝ)+1)^r
      have hx : 1 ≤ X := one_le_pow₀ (by simp)
      have hy : 1 ≤ L^k := one_le_pow₀ hl
      obtain ⟨e,he,M,m,mc,mm,t⟩ := common k hc hx hy ha (size k) (a k)
      refine ⟨z*e^n,mul_ne_zero hz (pow_ne_zero _ he),?_⟩
      have st := Words.step (T.matrix k) (T.constants k) e m mc mm g
      rw [map_mul,aeval_C,MvPolynomial.algebraMap_eq,mul_assoc,← map_mul] at st
      rw [Tower.push]
      apply st.mono
      rw [Fintype.card_fin]
      have mp := m.1
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t n) (exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul,← exp_add,exp_le_exp]
      have xp : 0 ≤ X := by linarith
      have yp : 0 ≤ L^k := by linarith
      have inc := mul_le_mul_of_nonneg_right le (show 0 ≤ X*X*L^k by positivity)
      simp only [H,cost,sum_range_succ,pow_add]
      unfold X W at inc
      linarith
  refine ⟨E,inferInstance,le_sup_left,D,L,r+r,dp,hl,Eventually.of_forall fun k => ?_⟩
  obtain ⟨z,hz,g⟩ := iter k
  refine ⟨z,hz,fun m => ?_⟩
  have v := g.coeffs m
  rw [mul_comm,coeff_C_mul] at v
  exact v.2
