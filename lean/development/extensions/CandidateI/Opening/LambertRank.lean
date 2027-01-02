import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoLambertBase

/-!
# Linear rank of the Lambert sums at the reciprocal of an integer

Article I, Section 13, remark after Theorem 13.4 (`scalarcells`): "At `1/b`, `b ≥ 2` an integer, the dimension over `ℚ` spanned by `1`
and a finite list of such sums is one plus the rank of their weight vectors over `ℚ` modulo finitely supported vectors."

* `lambert_combination`: a rational combination of the sums is rational exactly when the same combination of the weights has
  finite support.
* `lambert_linear_rank`: the dimension.

Both use input (a), through the integer example of Theorem 13.4 (`I4Descenso.Lambert.intBase`).
-/

set_option autoImplicit false

open ArticleI I4Descenso I4Descenso.Lambert

noncomputable section
namespace CandidateI.Opening

/-- The vectors of finite support, in `ℚ^M`. -/
def finiteVectors (M : Type) : Submodule ℚ (M → ℚ) where
  carrier := {w | (Function.support w).Finite}
  add_mem' ha hb := (ha.union hb).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' c w h := h.subset (Function.support_const_smul_subset c w)

variable {S : Finset ℕ} {I : Type} [Fintype I]

/-- `∑_{s ∈ M_S} ω(s)/(b^s - 1)`. -/
def lambertSum (b : ℤ) (ω : Fib.mono S → ℤ) : ℝ := ∑' n : Fib.mono S, (ω n : ℝ) / ((b : ℝ) ^ n.val - 1)

/-- Polynomial growth of an integer weight on `M_S`. -/
def Growth (ω : Fib.mono S → ℤ) : Prop := ∃ C p : ℕ, ∀ n : Fib.mono S, (ω n).natAbs ≤ C * (n.val + 2) ^ p

/-- The sum converges. Uses: input (a), only because the proof quotes `I4Descenso.Lambert.intBase`, which states the
convergence and the irrationality together. -/
theorem lambert_summable [ExternalInput.Evertse] (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : Fib.mono S → ℤ} (growth : Growth ω) :
    Summable fun n : Fib.mono S => (ω n : ℝ) / ((b : ℝ) ^ n.val - 1) := by
  by_cases inf : (Function.support ω).Infinite
  · exact (intBase hs b hb ω growth inf).1
  · refine summable_of_hasFiniteSupport ((Set.not_infinite.mp inf).subset fun n hn => ?_)
    intro h
    exact hn (by simp [h])

theorem growth_sum {ω : I → Fib.mono S → ℤ} (growth : ∀ i, Growth (ω i)) (e : I → ℤ) :
    Growth fun n => ∑ i, e i * ω i n := by
  choose C p h using growth
  refine ⟨∑ i, (e i).natAbs * C i, ∑ i, p i, fun n => ?_⟩
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Int.natAbs_mul, mul_assoc]
  refine Nat.mul_le_mul_left _ ((h i n).trans (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem common_denominator (c : I → ℚ) : ∃ D : ℕ, D ≠ 0 ∧ ∃ e : I → ℤ, ∀ i, (e i : ℚ) = D * c i := by
  classical
  refine ⟨∏ i, (c i).den, Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_ne_zero, ?_⟩
  have h (i : I) : ∃ e : ℤ, (e : ℚ) = ((∏ i, (c i).den : ℕ) : ℚ) * c i := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (c i).den) (Finset.mem_univ i)
    refine ⟨k * (c i).num, ?_⟩
    rw [hk]
    push_cast
    linear_combination -(k : ℚ) * Rat.mul_den_eq_num (c i)
  choose e he using h
  exact ⟨e, he⟩

/-- **After Theorem 13.4**: "collect each type in a rational linear combination before testing its support. A finitely supported
vector gives a rational value, and otherwise Theorem 13.4 applies." Uses: input (a). -/
theorem lambert_combination [ExternalInput.Evertse] (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : I → Fib.mono S → ℤ}
    (growth : ∀ i, Growth (ω i)) (c : I → ℚ) :
    (∃ q : ℚ, (q : ℝ) = ∑ i, (c i : ℝ) * lambertSum b (ω i)) ↔
      (fun n => ∑ i, c i * (ω i n : ℚ)) ∈ finiteVectors (Fib.mono S) := by
  have value : ∑ i, (c i : ℝ) * lambertSum b (ω i) =
      ∑' n : Fib.mono S, ((∑ i, c i * (ω i n : ℚ) : ℚ) : ℝ) / ((b : ℝ) ^ n.val - 1) := by
    have h : ∀ i ∈ (Finset.univ : Finset I),
        Summable fun n : Fib.mono S => (c i : ℝ) * ((ω i n : ℝ) / ((b : ℝ) ^ n.val - 1)) :=
      fun i _ => (lambert_summable hs hb (growth i)).mul_left _
    simp only [lambertSum, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum h]
    refine tsum_congr fun n => ?_
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  constructor
  · rintro ⟨q, hq⟩
    by_contra inf
    have inf' : (Function.support fun n => ∑ i, c i * (ω i n : ℚ)).Infinite := inf
    obtain ⟨D, D0, e, he⟩ := common_denominator c
    have scale (n : Fib.mono S) : ((∑ i, e i * ω i n : ℤ) : ℚ) = D * ∑ i, c i * (ω i n : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he i, mul_assoc]
    have big : (Function.support fun n => ∑ i, e i * ω i n).Infinite := by
      refine inf'.mono fun n hn => Function.mem_support.mpr fun h => Function.mem_support.mp hn ?_
      have s := scale n
      rw [h, Int.cast_zero] at s
      exact (mul_eq_zero.mp s.symm).resolve_left (Nat.cast_ne_zero.mpr D0)
    have tr := (intBase hs b hb _ (growth_sum growth e) big).2
    have eq : (∑' n : Fib.mono S, ((∑ i, e i * ω i n : ℤ) : ℝ) / ((b : ℝ) ^ n.val - 1)) =
        algebraMap ℚ ℝ (D * q) := by
      have t (n : Fib.mono S) : ((∑ i, e i * ω i n : ℤ) : ℝ) / ((b : ℝ) ^ n.val - 1) =
          (D : ℝ) * (((∑ i, c i * (ω i n : ℚ) : ℚ) : ℝ) / ((b : ℝ) ^ n.val - 1)) := by
        have s := congrArg (fun x : ℚ => (x : ℝ)) (scale n)
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at s
        rw [s, mul_div_assoc]
      rw [tsum_congr t, tsum_mul_left, ← value, ← hq, eq_ratCast, Rat.cast_mul, Rat.cast_natCast]
    rw [eq] at tr
    exact tr (isAlgebraic_algebraMap _)
  · intro fin
    have fin' : (Function.support fun n => ∑ i, c i * (ω i n : ℚ)).Finite := fin
    refine ⟨∑ n ∈ fin'.toFinset, (∑ i, c i * (ω i n : ℚ)) / ((b : ℚ) ^ n.val - 1), ?_⟩
    rw [value, tsum_eq_sum (s := fin'.toFinset) fun n hn => by
      have z : ∑ i, c i * (ω i n : ℚ) = 0 := by simpa using hn
      rw [z, Rat.cast_zero, zero_div]]
    push_cast
    rfl

/-- **Article I, Section 13, remark after Theorem 13.4**: for `b ∈ ℤ` with `|b| ≥ 2` and integer weights `ω_i` of polynomial growth
on `M_S`, the dimension over `ℚ` spanned by `1` and the sums `∑_{s ∈ M_S} ω_i(s)/(b^s - 1)` is one plus the rank of the vectors
`ω_i` over `ℚ` modulo finitely supported vectors. Uses: input (a), through Theorem 13.4.
Difference: the list consists of the sums displayed in the theorem (the type `Θ_{0,1}`); lists with several types `Θ_i` are in
`CandidateI.Opening.ScalarRank`. -/
theorem lambert_linear_rank [ExternalInput.Evertse] (hs : PrimeSet S) {b : ℤ} (hb : 2 ≤ |b|) {ω : I → Fib.mono S → ℤ}
    (growth : ∀ i, Growth (ω i)) :
    Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun i => lambertSum b (ω i)))) =
      1 + Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun i => (finiteVectors (Fib.mono S)).mkQ fun n => (ω i n : ℚ))) := by
  classical
  let x : I → ℝ := fun i => lambertSum b (ω i)
  let P : Submodule ℚ ℝ := Submodule.span ℚ {1}
  let Q : Submodule ℚ ℝ := Submodule.span ℚ (insert (1 : ℝ) (Set.range x))
  let G := Fintype.linearCombination ℚ fun i => P.mkQ (x i)
  let H := Fintype.linearCombination ℚ fun i => (finiteVectors (Fib.mono S)).mkQ fun n => (ω i n : ℚ)
  have ker : G.ker = H.ker := by
    ext c
    have g : G c = P.mkQ (∑ i, (c i : ℝ) * x i) := by
      simp only [G, Fintype.linearCombination_apply, ← map_smul, ← map_sum, Rat.smul_def]
    have h : H c = (finiteVectors (Fib.mono S)).mkQ fun n => ∑ i, c i * (ω i n : ℚ) := by
      simp only [H, Fintype.linearCombination_apply, ← map_smul, ← map_sum]
      congr 1
      funext n
      simp [Finset.sum_apply]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, g, h, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, ← lambert_combination hs hb growth c,
      Submodule.mem_span_singleton]
    simp only [Rat.smul_def, mul_one, x]
  have ranks : Module.finrank ℚ G.range = Module.finrank ℚ H.range := by
    have a := G.finrank_range_add_finrank_ker
    have b := H.finrank_range_add_finrank_ker
    rw [ker] at a
    omega
  have finite : FiniteDimensional ℚ Q := FiniteDimensional.span_of_finite ℚ ((Set.finite_range x).insert 1)
  have le : P ≤ Q := Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have one : P.mkQ 1 = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (Set.mem_singleton _))
  have total := (P.mkQ.domRestrict Q).finrank_range_add_finrank_ker
  have r : (P.mkQ.domRestrict Q).range = G.range := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, Set.image_insert_eq, one, Submodule.span_insert_zero,
      Fintype.range_linearCombination, ← Set.range_comp]
    rfl
  have k : Module.finrank ℚ (P.mkQ.domRestrict Q).ker = 1 := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe le).finrank_eq]
    exact finrank_span_singleton one_ne_zero
  rw [r, k, ranks, Fintype.range_linearCombination] at total
  exact total.symm.trans (add_comm _ _)

end CandidateI.Opening
end
