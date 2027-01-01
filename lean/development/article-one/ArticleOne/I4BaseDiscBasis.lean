import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ArticleOne.I4BaseDisc
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace I4Base.Disc
open Polynomial
open scoped Classical
variable {K : Type} [Field K] (e : K →+* ℂ)

def term (F : PowerSeries K) (z : ℂ) (n : ℕ) :=
  e (PowerSeries.coeff n F) * z ^ n

def absConverges (F : PowerSeries K) :=
  ∀ z : ℂ, ‖z‖ < 1 → Summable fun n => ‖term e F z n‖

def value (F : PowerSeries K) (z : ℂ) := ∑' n, term e F z n

theorem valueContinuous (F : PowerSeries K) (h : absConverges e F) :
    ContinuousOn (value e F) {z | ‖z‖ < 1} := by
  intro z hz
  change ‖z‖ < 1 at hz
  obtain ⟨r,zr,r1⟩ := exists_between hz
  have r0 : 0 ≤ r := (norm_nonneg z).trans zr.le
  let s : Set ℂ := {w | ‖w‖ < r}
  have os : IsOpen s := isOpen_lt continuous_norm continuous_const
  have hr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r0]
  have cont : ContinuousOn (value e F) s := by
    refine continuousOn_tsum (fun n => ?_) (h (r : ℂ) (by rw [hr]; exact r1)) (fun n w hw => ?_)
    · exact (continuous_const.mul (continuous_id.pow n)).continuousOn
    · simp only [term,norm_mul,norm_pow,hr]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (show ‖w‖ ≤ r from le_of_lt hw) _) (norm_nonneg _)
  exact ((cont z zr).continuousAt (os.mem_nhds zr)).continuousWithinAt

theorem productValue (d n : K[X]) (F : PowerSeries K) (z : ℂ) (s : Summable fun k => ‖term e F z k‖)
    (eq : (d : PowerSeries K) * F = (n : PowerSeries K)) :
    d.eval₂ e z * value e F z = n.eval₂ e z := by
  have poly (p : K[X]) : HasSum (term e (p : PowerSeries K) z) (p.eval₂ e z) := by
    rw [eval₂_eq_sum,sum_def]
    have zero (k : ℕ) (hk : k ∉ p.support) : term e (p : PowerSeries K) z k = 0 := by
      simp [term,Polynomial.coeff_coe,notMem_support_iff.mp hk]
    simpa only [term,Polynomial.coeff_coe] using hasSum_sum_of_ne_finset_zero zero
  have conv (k : ℕ) : term e ((d : PowerSeries K) * F) z k =
      ∑ a ∈ Finset.antidiagonal k, term e (d : PowerSeries K) z a.1 * term e F z a.2 := by
    simp only [term,PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [map_mul,← Finset.mem_antidiagonal.mp ha,pow_add]
    ring
  have zd (k : ℕ) (hk : k ∉ d.support) : ‖term e (d : PowerSeries K) z k‖ = 0 := by
    simp [term,Polynomial.coeff_coe,notMem_support_iff.mp hk]
  rw [← (poly d).tsum_eq, value,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hasSum_sum_of_ne_finset_zero zd).summable s]
  simp only [← conv,eq,(poly n).tsum_eq]

theorem residualSum {I J : Type} [Fintype J] (f : I → PowerSeries K) (a : J → I)
    (M : I → J → K) (conv : ∀ i, absConverges e (f i)) (i : I) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (term e (f i - ∑ j, M i j • f (a j)) z)
      (value e (f i) z - ∑ j, e (M i j) * value e (f (a j)) z) := by
  have hf (k : I) : HasSum (term e (f k) z) (value e (f k) z) :=
    (conv k z hz).of_norm.hasSum
  have hs := hasSum_sum (s := Finset.univ)
    (f := fun j n => e (M i j) * term e (f (a j)) z n)
    (a := fun j => e (M i j) * value e (f (a j)) z)
    (fun j _ => (hf (a j)).mul_left (e (M i j)))
  have eq : term e (f i - ∑ j, M i j • f (a j)) z =
      fun n => term e (f i) z n - ∑ j, e (M i j) * term e (f (a j)) z n := by
    funext n
    simp only [term,map_sub,map_sum,PowerSeries.coeff_smul,smul_eq_mul,map_mul,sub_mul,
      Finset.sum_mul,mul_assoc]
  rw [eq]
  exact (hf i).sub hs

/-- An affine presentation using a sublist whose classes form a basis of the span. -/
structure Presentation (R : Submodule K (PowerSeries K)) {I : Type} (f : I → PowerSeries K)
    (J : Type) [Fintype J] where
  a : J → I
  injective : Function.Injective a
  span_eq : Submodule.span K (Set.range ((R.mkQ ∘ f) ∘ a)) =
    Submodule.span K (Set.range (R.mkQ ∘ f))
  independent : LinearIndependent K ((R.mkQ ∘ f) ∘ a)
  M : I → J → K
  coordinates : ∀ i, ∑ j, M i j • R.mkQ (f (a j)) = R.mkQ (f i)
  rows : ∀ j l, M (a j) l = if j = l then 1 else 0
  r : I → Regular e
  formal : ∀ i, f i = (∑ j, algebraMap K (PowerSeries K) (M i j) * f (a j)) + series e (r i)
  values : ∀ (α : K) (hα : ‖e α‖ < 1) i, value e (f i) (e α) =
    (∑ j, e (M i j) * value e (f (a j)) (e α)) + e (point e α hα (r i))

theorem presentation {I : Type} [Fintype I] (R : Submodule K (PowerSeries K))
    (reduce : ∀ F ∈ R, ∃ n d : K[X], d ≠ 0 ∧ IsCoprime n d ∧
      (d : PowerSeries K) * F = (n : PowerSeries K))
    (f : I → PowerSeries K) (conv : ∀ i, absConverges e (f i)) :
    ∃ (J : Type) (fin : Fintype J), Nonempty (@Presentation K _ e R I f J fin) := by
  obtain ⟨J,a,inj,sp,li⟩ := exists_linearIndependent' K (R.mkQ ∘ f)
  let _ : Fintype J := Fintype.ofInjective a inj
  have mem (i : I) : R.mkQ (f i) ∈ Submodule.span K (Set.range ((R.mkQ ∘ f) ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (mem i)
  classical
  have rows (j l : J) : M (a j) l = if j = l then 1 else 0 := by
    have h := Fintype.linearIndependent_iff.mp li (fun t => M (a j) t - (if j = t then 1 else 0))
    apply sub_eq_zero.mp (h ?_ l)
    simp only [sub_smul,Finset.sum_sub_distrib,hM,ite_smul,one_smul,zero_smul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sub_self _
  let F := fun i => f i - ∑ j, M i j • f (a j)
  have hF (i : I) : F i ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ (f i - ∑ j, M i j • f (a j)) = 0
    simp only [map_sub,map_sum,map_smul,sub_eq_zero]
    exact (hM i).symm
  have cv (i : I) : absConverges e (F i) :=
    fun z hz => (residualSum e f a M conv i z hz).summable.norm
  choose n d dn coprime eq using fun i => reduce _ (hF i)
  have quotient (i : I) (z : ℂ) (hz : ‖z‖ < 1) (nz : (d i).eval₂ e z ≠ 0) :
      value e (F i) z = (n i).eval₂ e z / (d i).eval₂ e z := by
    rw [eq_div_iff nz, mul_comm]
    exact productValue e (d i) (n i) (F i) z (cv i z hz) (eq i)
  obtain ⟨r,hr,hv⟩ := realizeFamily e n d F (fun i => value e (F i)) dn coprime
    (fun i => valueContinuous e (F i) (cv i)) quotient eq
  refine ⟨J,inferInstance,⟨⟨a,inj,sp,li,M,hM,rows,r,?_,?_⟩⟩⟩
  · intro i
    rw [hr i]
    simp only [F,Algebra.smul_def]
    abel
  · intro α hα i
    rw [hv α hα i]
    have he := (residualSum e f a M conv i (e α) hα).tsum_eq
    change value e (F i) (e α) = _ at he
    rw [he]
    abel

open MvPolynomial in
theorem Presentation.lift {I J : Type} [Fintype J] {R : Submodule K (PowerSeries K)}
    {f : I → PowerSeries K} (B : Presentation e R f J)
    (α : K) (hα : ‖e α‖ < 1)
    (ind : letI : Algebra K ℂ := e.toAlgebra; AlgebraicIndependent K
      (fun j => value e (f (B.a j)) (e α)))
    (P : MvPolynomial I K) (rel : eval₂Hom e (fun i => value e (f i) (e α)) P = 0) :
    let Q : MvPolynomial I (Regular e) := MvPolynomial.aeval (fun i => MvPolynomial.X i +
      MvPolynomial.C (algebraMap K (Regular e) (point e α hα (B.r i)) - B.r i)) P
    MvPolynomial.map (point e α hα).toRingHom Q = P ∧ Q.totalDegree = P.totalDegree ∧
    homogeneousComponent P.totalDegree Q = MvPolynomial.map (algebraMap K (Regular e))
      (homogeneousComponent P.totalDegree P) ∧ eval₂Hom (series e).toRingHom f Q = 0 := by
  have he := funext (B.values α hα)
  rw [he] at rel
  exact liftdegree e B.M B.r (f ∘ B.a) f B.formal α hα _ ind P rel

end I4Base.Disc
