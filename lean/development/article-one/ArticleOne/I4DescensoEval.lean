import ArticleOne.I4DescensoAnalytic
namespace I4Descenso
open Finset
open PowerSeries (coeff)
noncomputable section
variable {E : Type*} [NormedField E] [CharZero E] [CompleteSpace E] {α : E}
  {Z A : PS} {y z : E}

structure Represents (α : E) (Z : PS) (y : E) : Prop where
  conv : Summable fun n => ‖termAt α Z n‖
  val : valueAt α Z = y

theorem Represents.mul (h : Represents α Z y) (g : Represents α A z) :
    Represents α (Z*A) (y*z) := by
  have eq : termAt α (Z*A) = fun n => ∑ p ∈ antidiagonal n, termAt α Z p.1 * termAt α A p.2 := by
    funext n
    rw [termAt,PowerSeries.coeff_mul,Rat.cast_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro p hp
    have e := mem_antidiagonal.mp hp
    rw [Rat.cast_mul,termAt,termAt,← e,pow_add]
    ring
  constructor
  · rw [eq]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm h.conv g.conv
  · rw [← h.val,← g.val,valueAt,valueAt,valueAt,eq]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.conv g.conv).symm

theorem Represents.add (h : Represents α Z y) (g : Represents α A z) :
    Represents α (Z+A) (y+z) := by
  have eq : termAt α (Z+A) = fun n => termAt α Z n + termAt α A n := by
    funext n
    simp [termAt,add_mul]
  constructor
  · rw [eq]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (h.conv.add g.conv)
  · rw [← h.val,← g.val,valueAt,valueAt,valueAt,eq]
    exact h.conv.of_norm.tsum_add g.conv.of_norm

omit [CharZero E] [CompleteSpace E] in
theorem representsC (α : E) (q : ℚ) : Represents α (PowerSeries.C q) (q:E) := by
  have eq : termAt α (PowerSeries.C q) = fun n => if n = 0 then (q:E) else 0 := by
    funext n
    by_cases h : n = 0 <;> simp [termAt,PowerSeries.coeff_C,h]
  constructor
  · rw [eq]
    exact summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
  · rw [valueAt,eq,tsum_ite_eq]

theorem representsEval {I : Type} (P : MP I) (Y : I → PS)
    (conv : ∀ i, Summable fun n => ‖termAt α (Y i) n‖) :
    Represents α (MvPolynomial.aeval Y P) (MvPolynomial.aeval (fun i => valueAt α (Y i)) P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact representsC _ _
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact hp.mul ⟨conv i,rfl⟩
end
end I4Descenso
