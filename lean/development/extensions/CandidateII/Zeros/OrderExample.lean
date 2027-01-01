import CandidateII.Zeros.JetRanks
import CandidateII.Zeros.LossSeries
import CandidateII.Zeros.OpeningEquation

/-!
# The numerical example after formula (6.1) (Article II, label `profiles:smith`)

`q = 2`, `ℓ = 3`, `a(z) = 1 + (224/79) z`, `b(z) = 1 + z`, `F(z) = z/(1-z) + a(z) F(z²) + b(z) F(z⁶)` (the example of (1.7)).
The list is `F(x), F(x⁴), F(x³⁶)`, completed through the order `J`, with the terminal coordinates at `x⁴, x¹², x³⁶`. The linear
part of the values is `M` with rows `(a(z)a(z²), c(z), b(z)b(z⁶)), (1,0,0), (0,0,1)`, `c(z) = a(z)b(z²) + b(z)a(z⁶)`.

* `smithBases_of_factor`: `M = U diag(u^{e_i}) V` with `U, V` invertible over `K[[u]]` gives a Smith decomposition.
* `listDegree_eq`: formula (6.1) for this list, whose members lie at different levels.
* `order_example`: at `-1/2` the exponents are `(0,0,1)` and `R_J = 3J + 2`; at `2/3` they are `(0,0,0)` and `R_J = 3J + 3`.
* `derivative_middle`: `c'(-1/2) = 749/158`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II177 II195 II222 II228 II229 Finset
open II230 (off)
open scoped Classical Matrix

/-! ### Smith decompositions from a factorization -/

section Factor
variable {K : Type} [Field K] {r : ℕ}

/-- An invertible matrix as a linear equivalence. -/
def mulEquiv (U : Matrix (Fin r) (Fin r) (PowerSeries K)) (hU : IsUnit U.det) :
    (Fin r → PowerSeries K) ≃ₗ[PowerSeries K] (Fin r → PowerSeries K) :=
  LinearEquiv.ofLinearMap U.mulVecLin U⁻¹.mulVecLin
    (LinearMap.ext fun v => by
      change U *ᵥ (U⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      change U⁻¹ *ᵥ (U *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec])

/-- If `M = U diag(u^{e_1}, …, u^{e_r}) V` with `det U` and `det V` units, then the `u^{e_i}` are the invariant factors of
`M`. -/
theorem smithBases_of_factor {M U V : Matrix (Fin r) (Fin r) (PowerSeries K)} {e : Fin r → ℕ}
    (hU : IsUnit U.det) (hV : IsUnit V.det)
    (h : M = U * Matrix.diagonal (fun i => (PowerSeries.X : PowerSeries K) ^ e i) * V) :
    Nonempty (SmithBases M r e) := by
  have hc (i : Fin r) : ((Pi.basisFun (PowerSeries K) (Fin r)).map (mulEquiv V hV).symm) i =
      V⁻¹ *ᵥ Pi.single i 1 := by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hr (i : Fin r) : ((Pi.basisFun (PowerSeries K) (Fin r)).map (mulEquiv U hU)) i = U *ᵥ Pi.single i 1 := by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  refine ⟨{
    row := (Pi.basisFun (PowerSeries K) (Fin r)).map (mulEquiv U hU)
    place := Function.Embedding.refl _
    rest := 0
    col := ((Pi.basisFun (PowerSeries K) (Fin r)).map (mulEquiv V hV).symm).reindex
      (Equiv.sumEmpty (Fin r) (Fin 0)).symm
    diag := fun i => ?_
    zero := fun j => j.elim0 }⟩
  rw [Module.Basis.reindex_apply, Function.Embedding.refl_apply]
  change M *ᵥ ((Pi.basisFun (PowerSeries K) (Fin r)).map (mulEquiv V hV).symm) i = _
  have hd : Matrix.diagonal (fun i => (PowerSeries.X : PowerSeries K) ^ e i) *ᵥ Pi.single i 1 =
      (PowerSeries.X : PowerSeries K) ^ e i • (Pi.single i 1 : Fin r → PowerSeries K) := by
    funext k
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = i
    · rw [hk]
    · rw [Pi.single_eq_of_ne hk, mul_zero, mul_zero]
  rw [hc, hr, h, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul]

end Factor

/-! ### Two steps -/

section TwoSteps
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)

/-- The merged weights of two steps: `P_b = ∑_{d d' = b} a_d(z) a_{d'}(z^{qd})`. -/
theorem merged_two : merged a 2 =
    ∑ d ∈ a.S, ∑ d' ∈ a.S, Finsupp.single (d * d') (a.A d * (a.A d').comp (Polynomial.X ^ (q * d))) := by
  rw [merged_succ, merged_succ]
  change appendHom a 1 (appendHom a 0 (Finsupp.single 1 1)) = _
  rw [appendHom_single, map_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [appendHom_single]
  refine sum_congr rfl (fun d' _ => ?_)
  simp

theorem merged_two_support {b : ℕ} (hb : b ∈ (merged a 2).support) : ∃ d ∈ a.S, ∃ d' ∈ a.S, d * d' = b := by
  rw [Finsupp.mem_support_iff, merged_two, Finsupp.finsetSum_apply] at hb
  obtain ⟨d, hd, h⟩ := exists_ne_zero_of_sum_ne_zero hb
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨d', hd', h'⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.single_apply] at h'
  exact ⟨d, hd, d', hd', by_contra fun hne => h' (ite_eq_right hne)⟩

end TwoSteps

/-! ### The list `F(x), F(x⁴), F(x³⁶)` -/

section List
variable {K : Type} [Field K] [CharZero K]

/-- The terminal labels `1, 3, 9`: the coordinates are at `x⁴, x¹², x³⁶`. -/
def terminalLabel : Fin 3 → Lab 2 := ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]

/-- The observed points are `x, x⁴, x³⁶`. -/
def observedPower : Fin 3 → ℕ := ![1, 4, 36]

theorem terminalLabel_injective : Function.Injective terminalLabel := by decide

/-- `R_J` for the list, with `N = J + 1`: the transcendence degree of `(θ^j F)(x^p)`, `p ∈ {1,4,36}`, `j < N`. -/
def listDegree [Algebra K ℂ] (f : PowerSeries K) (x : K) (N : ℕ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K
    (Set.range (fun p : Fin 3 × Fin N => jets f (x ^ observedPower p.1) p.2.val)))

variable (a : Alphabet K 2 1 3)

/-- The matrix `M` of (1.8) at the point `x exp u`. -/
def listSeries (x : K) : Matrix (Fin 3) (Fin 3) (PowerSeries K) :=
  ![fun k => Polynomial.aeval (expPoint x) (merged a 2 (terminalLabel k).val), ![1, 0, 0], ![0, 0, 1]]

/-- The linear part of the completed list. -/
def listMatrix (x : K) (N : ℕ) : Matrix (Fin 3 × Fin N) (Fin 3 × Fin N) K := fun p z =>
  if p.1 = 0 then jetRow a x 2 (terminalLabel 0, p.2.val) (terminalLabel z.1, z.2.val)
  else if (p.1 = 1 ∧ z.1 = 0 ∨ p.1 = 2 ∧ z.1 = 2) ∧ p.2 = z.2 then 1 else 0

/-- Factor of the row `(θ^j F)(x^p)`: `j! / p^j`. -/
def listRow (N : ℕ) (p : Fin 3 × Fin N) : K := (p.2.val.factorial : K) / (observedPower p.1 : K) ^ p.2.val

/-- Factor of the column `(θ^i F)(x^{4b})`: `(4b)^i / i!`. -/
def listCol (N : ℕ) (z : Fin 3 × Fin N) : K :=
  ((2 ^ 2 * (terminalLabel z.1).val : ℕ) : K) ^ z.2.val / (z.2.val.factorial : K)

theorem observedPower_pos (p : Fin 3) : 0 < observedPower p := by revert p; decide

/-- The linear part of the list is `M` modulo `u^N`, up to an invertible rescaling of rows and columns. -/
theorem listMatrix_eq (x : K) (N : ℕ) : listMatrix a x N = Matrix.diagonal (listRow N) *
    (truncMatrix (listSeries a x) N * Matrix.diagonal (listCol N)) := by
  have fac (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  ext ⟨r, j⟩ ⟨k, i⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
  rcases hr with rfl | rfl | rfl
  · have e1 : listMatrix a x N (0, j) (k, i) =
        jetRow a x 2 (terminalLabel 0, j.val) (terminalLabel k, i.val) := ite_eq_left rfl
    have e2 : truncMatrix (listSeries a x) N (0, j) (k, i) = if i.val ≤ j.val then
        PowerSeries.coeff (j.val - i.val) (Polynomial.aeval (expPoint x) (merged a 2 (terminalLabel k).val))
        else 0 := rfl
    have h1 : (terminalLabel 0).val = 1 := rfl
    have h2 : observedPower 0 = 1 := rfl
    rw [e1, e2, jetRow_apply]
    simp only [h1, one_dvd, true_and, Nat.div_one, pow_one]
    by_cases hij : i.val ≤ j.val
    swap
    · rw [ite_eq_right hij, ite_eq_right hij, zero_mul, mul_zero]
    have h3 := coeff_expand x 1 (j.val - i.val) (merged a 2 (terminalLabel k).val)
    rw [pow_one, pow_one, Nat.cast_one, one_pow] at h3
    rw [ite_eq_left hij, ite_eq_left hij, h3, II222.coeff, listRow, listCol, h2]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
    simp only
    rw [ht, Nat.add_sub_cancel_left, Nat.cast_add_choose]
    have f1 := fac i.val
    have f2 := fac t
    have f3 := fac (i.val + t)
    simp only [Nat.cast_one, one_pow, div_one]
    push_cast
    field_simp
  all_goals
    simp only [listMatrix, truncMatrix, listSeries, listRow, listCol]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    by_cases hji : j = i
    · subst hji
      have f1 := fac j.val
      rcases hk with rfl | rfl | rfl <;>
        (simp [observedPower, terminalLabel]; try field_simp)
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hij : i.val ≤ j.val
      · have hs : j.val - i.val ≠ 0 := by omega
        rcases hk with rfl | rfl | rfl <;> simp [hji, PowerSeries.coeff_one, hs]
      · simp [hji, hij]

theorem rank_listMatrix (x : K) (N : ℕ) :
    (listMatrix a x N).rank = (truncMatrix (listSeries a x) N).rank := by
  have fac (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have u1 : IsUnit (Matrix.diagonal (listRow (K := K) N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => div_ne_zero (fac _)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (observedPower_pos p.1).ne')))).isUnit
  have u2 : IsUnit (Matrix.diagonal (listCol (K := K) N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.mul_pos (by norm_num) (terminalLabel p.1).property.1).ne')) (fac _))).isUnit
  rw [listMatrix_eq, Matrix.rank_mul_eq_right_of_isUnit_det _ _ u1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ u2]

end List

section Degree
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K]

/-- **Formula (6.1) for the list `F(x), F(x⁴), F(x³⁶)`**, whose members lie at different levels: if the terminal jets at
`x⁴, x¹², x³⁶` are independent, then `R_J` is the rank of `M` modulo `u^{J+1}`. -/
theorem listDegree_eq (e : Equation K 2 1 3) (hS : e.a.S = {1, 3}) {x : K} (hx : disk x)
    (ai : AlgebraicIndependent K (fun z : Obs 2 => jets e.f (x ^ (2 ^ 2 * z.1.val)) z.2)) (N : ℕ) :
    listDegree e.f x N = ((truncMatrix (listSeries e.a x) N).rank : Cardinal) := by
  let g : Fin 3 × Fin N → Obs 2 := fun z => (terminalLabel z.1, z.2.val)
  have hg : Function.Injective g := by
    intro z w hzw
    exact Prod.ext (terminalLabel_injective (congrArg Prod.fst hzw)) (Fin.ext (congrArg Prod.snd hzw))
  rw [← rank_listMatrix]
  refine (AffineElimination.affine_elimination (listMatrix e.a x N)
    (fun p : Fin 3 × Fin N => if p.1 = 0 then off e.a e.P (x ^ (terminalLabel 0).val) 2 p.2.val else 0)
    (fun p : Fin 3 × Fin N => jets e.f (x ^ observedPower p.1) p.2.val) (ai.comp g hg) ?_).1
  rintro ⟨r, j⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
  rcases hr with rfl | rfl | rfl
  · refine (jet_row e hx 2 ai (terminalLabel 0, j.val)).trans ?_
    rw [rowValue]
    congr 1
    have sub : (jetRow e.a x 2 (terminalLabel 0, j.val)).support ⊆ univ.image g := by
      rintro ⟨k, i⟩ hz
      rw [Finsupp.mem_support_iff, jetRow_apply] at hz
      split at hz
      · next hc =>
        have h1 : (terminalLabel 0).val = 1 := rfl
        simp only [h1, Nat.div_one, one_dvd, true_and] at hz hc
        have hs : k.val ∈ (merged e.a 2).support := by
          rw [Finsupp.mem_support_iff]
          intro h0
          rw [h0] at hz
          apply hz
          have ez (r : ℕ) : euler^[r] (0 : Polynomial K) = 0 := by
            have := euler_iterate_monomial (K := K) r 0 0
            simpa using this
          simp [II222.coeff, ez]
        obtain ⟨d, hd, d', hd', hdd⟩ := merged_two_support e.a hs
        rw [hS] at hd hd'
        have hk : ∃ s : Fin 3, terminalLabel s = k := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
          rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
          · exact ⟨0, Subtype.ext hdd⟩
          · exact ⟨1, Subtype.ext hdd⟩
          · exact ⟨1, Subtype.ext hdd⟩
          · exact ⟨2, Subtype.ext hdd⟩
        obtain ⟨s, rfl⟩ := hk
        exact mem_image.mpr ⟨(s, ⟨i, lt_of_le_of_lt hc j.isLt⟩), mem_univ _, rfl⟩
      · exact absurd rfl hz
    rw [Finsupp.sum_of_support_subset _ sub _ (fun _ _ => by rw [map_zero, zero_mul]),
      sum_image (fun a _ b _ hab => hg hab)]
    rfl
  · rw [sum_eq_single ((0, j) : Fin 3 × Fin N)]
    · have h1 : listMatrix e.a x N (1, j) (0, j) = 1 := by simp [listMatrix]
      rw [h1, map_one, one_mul, ite_eq_right (by change ¬ (1 : Fin 3) = 0; decide), map_zero, zero_add]
      rfl
    · rintro ⟨k, i⟩ - hne
      have h1 : listMatrix e.a x N (1, j) (k, i) = 0 := by
        simp only [listMatrix]
        rw [ite_eq_right (by decide), ite_eq_right]
        rintro ⟨h | h, rfl⟩
        · exact hne (by rw [h.2])
        · exact absurd h.1 (by decide)
      rw [h1, map_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · rw [sum_eq_single ((2, j) : Fin 3 × Fin N)]
    · have h1 : listMatrix e.a x N (2, j) (2, j) = 1 := by simp [listMatrix]
      rw [h1, map_one, one_mul, ite_eq_right (by change ¬ (2 : Fin 3) = 0; decide), map_zero, zero_add]
      rfl
    · rintro ⟨k, i⟩ - hne
      have h1 : listMatrix e.a x N (2, j) (k, i) = 0 := by
        simp only [listMatrix]
        rw [ite_eq_right (by decide), ite_eq_right]
        rintro ⟨h | h, rfl⟩
        · exact absurd h.1 (by decide)
        · exact hne (by rw [h.2])
      rw [h1, map_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h

omit [Algebra K ℂ] [IsAlgClosed K] in
/-- The Smith decomposition of `M` when `c(x exp u) = u^s w` with `w` invertible: the exponents are `0, s, 0`. -/
theorem listSeries_smith (a : Alphabet K 2 1 3) (x : K) {s : ℕ} {w : PowerSeries K} (hw : IsUnit w)
    (h : Polynomial.aeval (expPoint x) (merged a 2 3) = PowerSeries.X ^ s * w) :
    Nonempty (SmithBases (listSeries a x) 3 ![0, s, 0]) := by
  let U : Matrix (Fin 3) (Fin 3) (PowerSeries K) :=
    ![![Polynomial.aeval (expPoint x) (merged a 2 1), w, Polynomial.aeval (expPoint x) (merged a 2 9)],
      ![1, 0, 0], ![0, 0, 1]]
  have hU : U.det = -w := by
    rw [Matrix.det_fin_three]
    simp [U]
  refine smithBases_of_factor (U := U) (V := 1) (by rw [hU]; exact hw.neg) (by simp) ?_
  rw [Matrix.mul_one]
  ext r k : 2
  rw [Matrix.mul_diagonal]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hr with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    simp [U, listSeries, terminalLabel, h, mul_comm]

end Degree

/-! ### The numbers -/

section Numbers
variable {K : Type} [Field K] [CharZero K]

/-- `a(z) = 1 + (224/79) z`. -/
def workedA : Polynomial K := 1 + Polynomial.C (224 / 79) * Polynomial.X

/-- `b(z) = 1 + z`. -/
def workedB : Polynomial K := 1 + Polynomial.X

/-- `c(z) = a(z) b(z²) + b(z) a(z⁶)`. -/
def workedC : Polynomial K :=
  workedA * workedB.comp (Polynomial.X ^ 2) + workedB * workedA.comp (Polynomial.X ^ 6)

omit [CharZero K] in
theorem workedC_eval (x : K) : (workedC (K := K)).eval x =
    (1 + 224 / 79 * x) * (1 + x ^ 2) + (1 + x) * (1 + 224 / 79 * x ^ 6) := by
  simp [workedC, workedA, workedB]

/-- `c'(-1/2) = 749/158`. -/
theorem derivative_middle : (Polynomial.derivative (workedC (K := K))).eval (-1 / 2) = 749 / 158 := by
  have h : workedC (K := K) = 1 + Polynomial.C (224 / 79) * Polynomial.X +
      (1 + Polynomial.C (224 / 79) * Polynomial.X) * Polynomial.X ^ 2 +
      (1 + Polynomial.X) * (1 + Polynomial.C (224 / 79) * Polynomial.X ^ 6) := by
    simp only [workedC, workedA, workedB, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    ring
  rw [h]
  simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, map_natCast, Polynomial.eval_natCast]
  norm_num

/-- The order of `c(x exp u)` is `1` at `x = -1/2`. -/
theorem middle_at_neg_half : ∃ w : PowerSeries K, IsUnit w ∧
    Polynomial.aeval (expPoint (-1 / 2 : K)) (workedC (K := K)) = PowerSeries.X ^ 1 * w := by
  have h0 := coeff_expand (-1 / 2 : K) 1 0 workedC
  have h1 := coeff_expand (-1 / 2 : K) 1 1 workedC
  simp only [pow_one] at h0 h1
  have z0 : PowerSeries.coeff 0 (Polynomial.aeval (expPoint (-1 / 2 : K)) (workedC (K := K))) = 0 := by
    rw [h0, Function.iterate_zero, id_eq, workedC_eval]
    norm_num
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at z0
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr z0
  refine ⟨w, ?_, by rw [pow_one, hw]⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_succ_X_mul, ← hw, isUnit_iff_ne_zero, zero_add, h1, Function.iterate_one, euler,
    Polynomial.eval_mul, Polynomial.eval_X, derivative_middle]
  norm_num

/-- `c(x exp u)` is invertible at `x = 2/3`. -/
theorem middle_at_two_thirds : IsUnit (Polynomial.aeval (expPoint (2 / 3 : K)) (workedC (K := K))) := by
  have h0 := coeff_expand (2 / 3 : K) 1 0 workedC
  rw [pow_one, pow_one] at h0
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
    Function.iterate_zero, id_eq, workedC_eval, isUnit_iff_ne_zero]
  norm_num

variable [Algebra K ℂ] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

omit [Algebra K ℂ] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] in
theorem workedA_ne_zero : (workedA (K := K)) ≠ 0 := by
  intro h
  simpa [workedA] using congrArg (Polynomial.eval 0) h

omit [Algebra K ℂ] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] in
theorem workedB_ne_zero : (workedB (K := K)) ≠ 0 := by
  intro h
  simpa [workedB] using congrArg (Polynomial.eval 0) h

/-- The equation of the example (1.7) in the setting of Section 6. -/
def workedEquation {f : PowerSeries K} (hf : II178.Eqn f) : Equation K 2 1 3 :=
  openingEquation (le_refl 2) (by decide) workedA_ne_zero workedB_ne_zero hf

omit [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] in
theorem workedEquation_middle {f : PowerSeries K} (hf : II178.Eqn f) :
    merged (workedEquation hf).a 2 3 = workedC := by
  rw [merged_two]
  change (∑ d ∈ ({1, 3} : Finset ℕ), ∑ d' ∈ ({1, 3} : Finset ℕ), Finsupp.single (d * d')
    ((if d = 1 then workedA else workedB) *
      (if d' = 1 then workedA else workedB).comp (Polynomial.X ^ (2 * d)))) 3 = _
  rw [sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
  simp [workedC]

/-- Independence of the terminal jets at `x^{4n}`, `n` odd.

Uses: OpenAI library (through Theorem A.1). -/
theorem worked_terminal {f : PowerSeries K} (hf : II178.Eqn f) {x : K} (hx : disk x) :
    AlgebraicIndependent K (fun z : Obs 2 => jets f (x ^ (2 ^ 2 * z.1.val)) z.2) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) 3
  have hy : disk (x ^ 4) := power hx 4 (by norm_num)
  have H := (II178.independent204 (C := AlgebraicClosure (ZMod 3)) j (x ^ 4) hy.1 hy.2 f hf).comp
    (fun z : Obs 2 => (⟨(), (), z.1, z.2⟩ : Label 2 (fun _ : Unit => Unit)))
    (fun z w h => by simpa [Prod.ext_iff] using h)
  convert H using 1
  funext z
  simp only [Function.comp_apply, jets, ev, II107.term, value, map_pow, ← pow_mul]
  refine tsum_congr (fun i => ?_)
  ring_nf

/-- **The example after (6.1).** For `F(z) = z/(1-z) + (1 + (224/79) z) F(z²) + (1+z) F(z⁶)` let `R_J` be the transcendence degree
of the numbers `(θ^j F)(x), (θ^j F)(x⁴), (θ^j F)(x³⁶)`, `0 ≤ j ≤ J`. At `x = -1/2` the matrix `M(x exp u)` has the exponents
`0, 1, 0` and `R_J = 3J + 2`; at `x = 2/3` they are `0, 0, 0` and `R_J = 3J + 3`.

Uses: OpenAI library (through Theorem A.1). -/
theorem order_example {f : PowerSeries K} (hf : II178.Eqn f) :
    (Nonempty (SmithBases (listSeries (workedEquation hf).a (-1 / 2)) 3 ![0, 1, 0]) ∧
      ∀ J : ℕ, listDegree f (-1 / 2) (J + 1) = ((3 * J + 2 : ℕ) : Cardinal)) ∧
    (Nonempty (SmithBases (listSeries (workedEquation hf).a (2 / 3)) 3 ![0, 0, 0]) ∧
      ∀ J : ℕ, listDegree f (2 / 3) (J + 1) = ((3 * J + 3 : ℕ) : Cardinal)) := by
  have h1 : disk (-1 / 2 : K) := by
    constructor <;> norm_num [map_ofNat, norm_div, Complex.norm_ofNat]
  have h2 : disk (2 / 3 : K) := by
    constructor <;> norm_num [map_ofNat, norm_div, Complex.norm_ofNat]
  obtain ⟨w, hw, e1⟩ := middle_at_neg_half (K := K)
  have s1 := listSeries_smith (workedEquation hf).a (-1 / 2) hw (by rw [workedEquation_middle hf, e1])
  have s2 := listSeries_smith (workedEquation hf).a (2 / 3) (s := 0) (middle_at_two_thirds (K := K))
    (by rw [workedEquation_middle hf, pow_zero, one_mul])
  refine ⟨⟨s1, fun J => ?_⟩, ⟨s2, fun J => ?_⟩⟩
  · obtain ⟨B⟩ := s1
    refine (listDegree_eq (workedEquation hf) rfl h1 (worked_terminal hf h1) (J + 1)).trans ?_
    rw [rank_truncMatrix B, Fin.sum_univ_three]
    congr 1
    simp
    omega
  · obtain ⟨B⟩ := s2
    refine (listDegree_eq (workedEquation hf) rfl h2 (worked_terminal hf h2) (J + 1)).trans ?_
    rw [rank_truncMatrix B, Fin.sum_univ_three]
    congr 1
    simp
    omega

end Numbers

end CandidateII.Zeros
