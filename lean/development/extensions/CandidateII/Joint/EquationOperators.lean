import CandidateII.Joint.WeightOperators
import CandidateII.Mixed.Tower

/-!
# The weight operators of the constant equations

Article II, Section 5.3 (`core:mixed`), before Theorem 5.6: `S_i = a_i + b_i V_ℓ + ℓ ∑_{d ∈ I_i} c_{id} V_d` is an
element of the ring of the finite combinations `∑ λ_n V_n`, a polynomial ring in the `V_p`;
`W_i = Θ_{0,1} + V_q S_i W_i`; "distinct operators are distinct elements of the polynomial ring".

* `weightOperator`: `S` in the monoid algebra of `WeightOperators.lean`, as printed. `coeff_weightOperator`: its
  coefficient at `V_n` is `ConstEq.symbol` at `n`.
* `weightOperator_eq_iff`, `weightOperators_distinct`, `polynomials_distinct`: two operators are equal exactly when
  the symbols are equal; the hypothesis of Theorem 5.6 (ii) in the form `Function.Injective fun i => (S i).symbol`
  says that the `S_i` are distinct elements of the ring, or of the polynomial ring in the `V_p`.
* `series_equation`: the series of `W q S.symbol`, used in Theorem 5.6, satisfies `W = Θ_{0,1} + V_q S W` for the
  action of this ring.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Operators

open CandidateII.Mixed

variable (K : Type) [Field K] {l q : ℕ} [hp : Fact l.Prime]

/-- `S = a + b V_ℓ + ℓ ∑_{d ∈ I} c_d V_d`. -/
def weightOperator (E : ConstEq l q) : MonoidAlgebra K ℕ+ :=
  algebraMap K _ (E.a : K) + (E.b : K) • V K l.toPNat' +
    (l : K) • ∑ d ∈ E.I, (E.c d : K) • V K d.toPNat'

theorem coeff_V (n k : ℕ+) : (V K n).coeff k = if k = n then 1 else 0 := by
  change (MonoidAlgebra.single n (1 : K)).coeff k = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

theorem coeff_V_nat {d : ℕ} (hd : 0 < d) (n : ℕ+) : (V K d.toPNat').coeff n = if d = (n : ℕ) then 1 else 0 := by
  have h : n = d.toPNat' ↔ d = (n : ℕ) := by
    rw [← PNat.coe_inj, Nat.toPNat'_coe, ite_eq_left hd, eq_comm]
  rw [coeff_V]
  simp only [h]

variable [CharZero K]

/-- The coefficient of `V_n` in `S`. -/
theorem coeff_weightOperator (E : ConstEq l q) (n : ℕ+) :
    (weightOperator K E).coeff n = (E.symbol (n : ℕ) : K) := by
  have h1 : (algebraMap K (MonoidAlgebra K ℕ+) (E.a : K)).coeff n =
      ((Finsupp.single 1 E.a (n : ℕ) : ℚ) : K) := by
    have e : (1 : MonoidAlgebra K ℕ+) = V K (1 : ℕ).toPNat' := (map_one (V K)).symm
    rw [Algebra.algebraMap_eq_smul_one, e, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      coeff_V_nat K Nat.one_pos, Finsupp.single_apply]
    split <;> simp
  have h2 : ((E.b : K) • V K l.toPNat').coeff n = ((Finsupp.single l E.b (n : ℕ) : ℚ) : K) := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_V_nat K hp.out.pos, Finsupp.single_apply]
    split <;> simp
  have h3 (d : ℕ) (hd : d ∈ E.I) : ((l : K) • (E.c d : K) • V K d.toPNat').coeff n =
      ((Finsupp.single d ((l : ℚ) * E.c d) (n : ℕ) : ℚ) : K) := by
    rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      coeff_V_nat K (Nat.zero_lt_of_lt (E.letters d hd).1), Finsupp.single_apply]
    split <;> simp
  rw [weightOperator, Finset.smul_sum, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, h1, h2, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl h3,
    ConstEq.symbol, Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
  push_cast
  rfl

omit [CharZero K] in
variable {K} in
theorem symbol_pos (E : ConstEq l q) {d : ℕ} (h : d ∈ E.symbol.support) : d ≠ 0 := by
  rcases E.mem_support h with rfl | rfl | h
  · exact one_ne_zero
  · exact hp.out.ne_zero
  · exact (Nat.zero_lt_of_lt (E.letters d h).1).ne'

/-- Two weight operators are equal exactly when their symbols are. -/
theorem weightOperator_eq_iff {E E' : ConstEq l q} :
    weightOperator K E = weightOperator K E' ↔ E.symbol = E'.symbol := by
  constructor
  · intro h
    have zero (F : ConstEq l q) : F.symbol 0 = 0 :=
      Finsupp.notMem_support_iff.mp fun h0 => symbol_pos F h0 rfl
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero, zero]
    · have h1 := coeff_weightOperator K E n.toPNat'
      rw [h, coeff_weightOperator, Nat.toPNat'_coe, ite_eq_left hn] at h1
      exact_mod_cast h1.symm
  · intro h
    ext n
    rw [coeff_weightOperator, coeff_weightOperator, h]

/-- The hypothesis of Theorem 5.6 (ii): the `S_i` are distinct elements of the ring of the operators `V_n`. -/
theorem weightOperators_distinct {r : ℕ} (S : Fin r → ConstEq l q) :
    Function.Injective (fun i => weightOperator K (S i)) ↔ Function.Injective (fun i => (S i).symbol) :=
  ⟨fun h _ _ e => h ((weightOperator_eq_iff K).mpr e), fun h _ _ e => h ((weightOperator_eq_iff K).mp e)⟩

/-- The same in the polynomial ring `K[V_p : p prime]`. -/
theorem polynomials_distinct {r : ℕ} (S : Fin r → ConstEq l q) :
    Function.Injective (fun i => polynomialEquiv K (weightOperator K (S i))) ↔
      Function.Injective (fun i => (S i).symbol) :=
  ((polynomialEquiv K).injective.of_comp_iff _).trans (weightOperators_distinct K S)

omit [CharZero K] in
theorem act_dilate (n : ℕ+) (f : PowerSeries K) : act K (V K n) f = dilate (n : ℕ) f := by
  rw [act_V, dilate, dite_eq_right n.ne_zero]

/-- The action of `S` on a power series. -/
theorem act_weightOperator (E : ConstEq l q) (f : PowerSeries K) : act K (weightOperator K E) f =
    ∑ d ∈ E.symbol.support, PowerSeries.C (E.symbol d : K) * dilate d f := by
  have z (d : ℕ) : PowerSeries.C ((0 : ℚ) : K) * dilate d f = 0 := by
    rw [Rat.cast_zero, map_zero, zero_mul]
  have ad (d : ℕ) (x y : ℚ) : PowerSeries.C ((x + y : ℚ) : K) * dilate d f =
      PowerSeries.C (x : K) * dilate d f + PowerSeries.C (y : K) * dilate d f := by
    rw [Rat.cast_add, map_add, add_mul]
  change _ = E.symbol.sum fun d x => PowerSeries.C (x : K) * dilate d f
  rw [ConstEq.symbol, Finsupp.sum_add_index' z ad, Finsupp.sum_add_index' z ad, Finsupp.sum_single_index (z _),
    Finsupp.sum_single_index (z _), ← Finsupp.sum_finsetSum_index z ad, weightOperator, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, act_dilate, Nat.toPNat'_coe,
    ite_eq_left hp.out.pos, Finset.smul_sum]
  have one : dilate 1 f = f := by rw [dilate, dite_eq_right one_ne_zero, PowerSeries.expand_one_apply]
  rw [one, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  refine congrArg _ (Finset.sum_congr rfl fun d hd => ?_)
  have pos : 0 < d := Nat.zero_lt_of_lt (E.letters d hd).1
  rw [Finsupp.sum_single_index (z _), map_smul, LinearMap.smul_apply, act_dilate, Nat.toPNat'_coe, ite_eq_left pos,
    smul_smul, PowerSeries.smul_eq_C_mul]
  push_cast
  rfl

/-- `W = Θ_{0,1} + V_q S W` for the series `W` of Theorem 5.6; `Θ_{0,1} = z/(1-z)` is
`CandidateII.Mixed.toSeries_theta`. -/
theorem series_equation (hq : 2 ≤ q) (E : ConstEq l q) :
    toSeries (W q E.symbol : ArithmeticFunction K) = toSeries theta +
      act K (V K q.toPNat' * weightOperator K E) (toSeries (W q E.symbol)) := by
  have h := toSeries_sol (K := K) hq E.symbol (fun d hd => symbol_pos E hd) theta
  rw [map_mul, Module.End.mul_apply, act_weightOperator, act_dilate, Nat.toPNat'_coe, ite_eq_left (by omega)]
  exact h

end CandidateII.Joint.Operators
