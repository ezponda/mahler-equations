import WindowSeriesBounds
import WindowFilterProduct

/-! Uniform Taylor bounds for the chosen integer filters. The
number of positions and each filter mass are fixed across radii. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial

theorem intCoeffLeMass (P : Polynomial ℤ) (n : ℕ) :
    (P.coeff n).natAbs ≤ filterMass P := by
  by_cases hn : n ∈ P.support
  · exact single_le_sum (f := fun n => (P.coeff n).natAbs)
      (fun _ _ => Nat.zero_le _) hn
  · rw [Polynomial.notMem_support_iff.mp hn,Int.natAbs_zero]
    exact Nat.zero_le _

theorem boxTaylorBound (P : Polynomial ℤ) (H : ℕ) (Hpos : 0 < H) (M : ℕ)
    (bound : filterMass P ≤ M) :
    TaylorBound (boxPolynomial P H : Series) M 0 := by
  intro n
  change ‖embed (PowerSeries.coeff n (boxPolynomial P H : Series))‖ ≤ _
  rw [Polynomial.coeff_coe,boxPolynomial,Polynomial.coeff_expand Hpos]
  simp only [pow_zero,mul_one]
  split
  · rw [Polynomial.coeff_map,Int.coe_castRingHom,map_intCast,Complex.norm_intCast]
    have e : |P.coeff (n/H)| ≤ (M:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (intCoeffLeMass P (n/H)).trans bound
    exact_mod_cast e
  · simp only [map_zero,norm_zero,Nat.cast_nonneg]

theorem TaylorBound.raise {f : Series} {C E : ℝ} {a b : ℕ}
    (h : TaylorBound f C a) (hc : C ≤ E) (hd : a ≤ b) (Ep : 0 ≤ E) :
    TaylorBound f E b := by
  intro n
  have one : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (h n).trans (mul_le_mul hc (pow_le_pow_right₀ one hd) (by positivity) Ep)

private theorem coe_combinedWindowFilter {π : Type} (positions : Finset π) (H : π → ℕ)
    (P : π → Polynomial ℤ) :
    (combinedWindowFilter positions H P : Series) = ∏ q ∈ positions, (boxPolynomial (P q) (H q) : Series) := by
  unfold combinedWindowFilter
  induction positions using Finset.induction_on with
  | empty => simp only [prod_empty,Polynomial.coe_one]
  | insert q U hq ih => rw [prod_insert hq,prod_insert hq,Polynomial.coe_mul,ih]

theorem combinedFilterTaylorBound {π : Type} (positions : Finset π) (H : π → ℕ)
    (P : π → Polynomial ℤ) (M N : ℕ) (M1 : 1 ≤ M) (nCap : positions.card ≤ N)
    (positive : ∀ q ∈ positions, 0 < H q) (mass : ∀ q ∈ positions, filterMass (P q) ≤ M) :
    TaylorBound (combinedWindowFilter positions H P : Series) ((M:ℝ)^N) N := by
  rw [coe_combinedWindowFilter]
  have own : TaylorBound (∏ q ∈ positions, (boxPolynomial (P q) (H q) : Series))
      ((M:ℝ)^positions.card) positions.card := by
    induction positions using Finset.induction_on with
    | empty =>
      intro n
      simp only [prod_empty,card_empty,pow_zero,mul_one]
      by_cases zero : n = 0
      · subst n
        simp [component]
      · simp [component,PowerSeries.coeff_one,zero]
    | insert q U hq ih =>
      have qin : q ∈ insert q U := mem_insert_self _ _
      have m := boxTaylorBound (P q) (H q) (positive _ qin) M (mass _ qin)
      have rest := ih ((Nat.le_succ _).trans (by simpa only [card_insert_of_notMem hq] using nCap))
        (fun q h => positive q (mem_insert_of_mem h)) (fun q h => mass q (mem_insert_of_mem h))
      rw [prod_insert hq,card_insert_of_notMem hq]
      simpa only [pow_succ',zero_add] using m.mul rest
        (Nat.cast_nonneg M) (pow_nonneg (Nat.cast_nonneg M) _)
  exact own.raise (pow_le_pow_right₀ (by exact_mod_cast M1) nCap) nCap (by positivity)

end ArticleI.Manuscript
