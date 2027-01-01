import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaTerm
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped NumberField Classical
variable {K α ι κ : Type} [Field K] [NumberField K] [Fintype κ]
    {τ : ι → K} {J : ι → κ → K} {L T h : ℝ}
    (ht : DenHouse τ T) (hj : DenHouse (fun x : ι × κ => J x.1 x.2) L)

variable [Fintype ι]

theorem supportBound (A : MvPolynomial ι K) (u : ℕ) (hu : A.totalDegree ≤ u) :
    A.support.card ≤ (u+1)^Fintype.card ι := by
  let f : A.support → ι → Fin (u+1) := fun t i =>
    ⟨t.val i,Nat.lt_succ_of_le (by
      apply le_trans _ ((le_totalDegree t.property).trans hu)
      unfold Finsupp.sum
      by_cases hi : i ∈ t.val.support
      · exact single_le_sum (f:=fun i => t.val i) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi])⟩
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun e i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem transformedHouse (u : ℕ) (A : MvPolynomial ι K) (hu : A.totalDegree ≤ u)
    (ha : ∀ t ∈ A.support, IntegralHouse (A.coeff t) h) :
    PolyHouse (transformed (ht.q*hj.q) u τ J A)
      (h+u*(T+L+log (Fintype.card κ+1))+Fintype.card ι*log (u+1)) := by
  intro z
  rw [transformed,A.as_sum,map_sum,mul_sum,coeff_sum]
  apply IntegralHouse.sum
  · intro t hmem
    exact scaledTerm ht hj u t ((le_totalDegree hmem).trans hu) (ha t hmem) z
  · rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    exact_mod_cast supportBound A u hu

theorem PolyHouse.lift {P : MvPolynomial κ K} (hp : PolyHouse P L) :
    ∃ W : MvPolynomial κ (𝓞 K), MvPolynomial.map (algebraMap (𝓞 K) K) W = P := by
  unfold PolyHouse IntegralHouse at hp
  choose y e _ using hp
  refine ⟨∑ t ∈ P.support, monomial t (y t),?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  apply sum_congr rfl
  intro t _
  rw [map_monomial]
  exact congrArg (monomial t) (e t)

end I4Dispersa
