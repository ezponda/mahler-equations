import CandidateII.Mixed.Tower

/-!
# The chain of a list of constant equations and the values of the `W_i`

`chainSymbols E` is the chain `T_0, …, T_{r-1}` of a list of constant equations
(repetitions allowed), extended by zero. `newton T i j = Π_{h<j} (T_i - T_h)` is the
coefficient in (mixed:back). `Letters q a`: finite support, all labels positive and
prime to `q`; it holds for every `newton T i j` (`letters_newton`).
`ev_W_expand` writes `W_i(β^n)` as a finite combination of the values
`U_j(β^{n d})`, `d` prime to `q`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

variable {K : Type*} [Field K]

theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction K) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ArithmeticFunction.add_apply, ih]

theorem dil_zero : (dil 0 : ArithmeticFunction K) = 0 := by
  ext n
  rw [dil_apply, ArithmeticFunction.zero_apply]
  by_cases h : n = 0 <;> simp [h]

theorem dil_mul_dil (m n : ℕ) : (dil m : ArithmeticFunction K) * dil n = dil (m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [dil_zero, zero_mul, zero_mul, dil_zero]
  ext k
  rw [dil_mul_apply hm.ne', dil_apply, dil_apply]
  by_cases hk : k = 0
  · subst hk
    simp
  · by_cases hmk : m ∣ k
    · obtain ⟨c, rfl⟩ := hmk
      have hc : c ≠ 0 := by
        rintro rfl
        exact hk (mul_zero m)
      rw [ite_eq_left (dvd_mul_right m c), Nat.mul_div_cancel_left c hm]
      simp [hk, hc, mul_right_inj' hm.ne']
    · rw [ite_eq_right hmk]
      have h' : k ≠ m * n := fun h => hmk ⟨n, h⟩
      simp [hk, h']

/-- A finitely supported arithmetic function is a finite combination of dilations. -/
theorem eq_sum_dil {f : ArithmeticFunction K} {s : Finset ℕ} (hs : SuppIn s f) :
    f = ∑ d ∈ s, f d • dil d := by
  classical
  ext n
  rw [finset_sum_apply]
  simp only [ArithmeticFunction.smul_map, dil_apply, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hs n h

theorem dil_mul_sum {f : ArithmeticFunction K} {s : Finset ℕ} (hs : SuppIn s f) (n : ℕ) :
    (dil n : ArithmeticFunction K) * f = ∑ d ∈ s, f d • dil (n * d) := by
  conv_lhs => rw [eq_sum_dil hs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [mul_smul_comm, dil_mul_dil]

/-! ### Letters prime to `q` -/

/-- Positive labels prime to `q`. -/
def primeTo (q : ℕ) : Set ℕ := {d | 0 < d ∧ Nat.Coprime d q}

theorem primeTo_mul {q : ℕ} : ∀ x ∈ primeTo q, ∀ y ∈ primeTo q, x * y ∈ primeTo q :=
  fun _ hx _ hy => ⟨Nat.mul_pos hx.1 hy.1, Nat.Coprime.mul_left hx.2 hy.2⟩

theorem one_mem_primeTo (q : ℕ) : 1 ∈ primeTo q := ⟨Nat.one_pos, Nat.coprime_one_left q⟩

/-- Finite support, every label positive and prime to `q`. -/
def Letters (q : ℕ) (a : ArithmeticFunction K) : Prop :=
  (Function.support a).Finite ∧ Function.support a ⊆ primeTo q

theorem Letters.mul {q : ℕ} {a b : ArithmeticFunction K} (ha : Letters q a) (hb : Letters q b) :
    Letters q (a * b) :=
  ⟨finite_support_mul ha.1 hb.1, support_mul_of primeTo_mul ha.2 hb.2⟩

theorem Letters.sub {q : ℕ} {a b : ArithmeticFunction K} (ha : Letters q a) (hb : Letters q b) :
    Letters q (a - b) :=
  ⟨(ha.1.union hb.1).subset (support_sub_of Set.subset_union_left Set.subset_union_right),
    support_sub_of ha.2 hb.2⟩

theorem letters_one (q : ℕ) : Letters q (1 : ArithmeticFunction K) :=
  ⟨(Set.finite_singleton 1).subset (support_one_subset (Set.mem_singleton 1)),
    support_one_subset (one_mem_primeTo q)⟩

theorem letters_prod {q : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction K)
    (ha : ∀ i ∈ s, Letters q (a i)) : Letters q (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using letters_one (K := K) q
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Letters.suppIn {q : ℕ} {a : ArithmeticFunction K} (ha : Letters q a) :
    SuppIn ha.1.toFinset a :=
  suppIn_of_finite ha.1

theorem Letters.mem {q : ℕ} {a : ArithmeticFunction K} (ha : Letters q a) {d : ℕ}
    (hd : d ∈ ha.1.toFinset) : 0 < d ∧ Nat.Coprime d q :=
  ha.2 (ha.1.mem_toFinset.mp hd)

/-! ### The chain of a list -/

/-- The chain `T_0, …, T_{r-1}` of a list of constant equations, extended by zero. -/
def chainSymbols {l q r : ℕ} (E : Fin r → ConstEq l q) (j : ℕ) : ℕ →₀ ℚ :=
  if h : j < r then (E ⟨j, h⟩).symbol else 0

theorem chainSymbols_of_lt {l q r : ℕ} (E : Fin r → ConstEq l q) (i : Fin r) :
    chainSymbols E i.val = (E i).symbol := by
  rw [chainSymbols, dite_eq_left i.2]

theorem support_chainSymbols {l q r : ℕ} (hl : 0 < l) (hql : Nat.Coprime q l)
    (E : Fin r → ConstEq l q) (j : ℕ) {d : ℕ} (hd : d ∈ (chainSymbols E j).support) :
    0 < d ∧ Nat.Coprime d q := by
  unfold chainSymbols at hd
  split_ifs at hd with h
  · exact (E ⟨j, h⟩).support_coprime hl hql hd
  · simp at hd

theorem letters_op {q : ℕ} (P : ℕ →₀ ℚ) (hP : ∀ d ∈ P.support, 0 < d ∧ Nat.Coprime d q) :
    Letters q (op P : ArithmeticFunction K) :=
  ⟨(Finset.finite_toSet _).subset (support_op_subset P),
    fun _ hd => hP _ (Finset.mem_coe.mp (support_op_subset P hd))⟩

/-- The coefficient `Π_{h<j} (T_i - T_h)` of (mixed:back). -/
def newton (T : ℕ → ℕ →₀ ℚ) (i j : ℕ) : ArithmeticFunction K :=
  ∏ h ∈ range j, (op (T i) - op (T h))

theorem letters_newton {q : ℕ} (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (i j : ℕ) :
    Letters q (newton T i j : ArithmeticFunction K) :=
  letters_prod _ _ (fun h _ => (letters_op _ (hT i)).sub (letters_op _ (hT h)))

theorem back_newton {q : ℕ} (hq : q ≠ 1) (T : ℕ → ℕ →₀ ℚ) (i : ℕ) :
    (W q (T i) : ArithmeticFunction K) =
      ∑ j ∈ range (i + 1), newton T i j * U q T j :=
  back hq T i

/-- Distinct symbols give a nonzero diagonal coefficient in the domain of dilations. -/
theorem newton_diag_ne_zero [CharZero K] (T : ℕ → ℕ →₀ ℚ)
    (hpos : ∀ j, ∀ d ∈ (T j).support, d ≠ 0) {i : ℕ}
    (hinj : ∀ h < i, T i ≠ T h) : (newton T i i : ArithmeticFunction K) ≠ 0 := by
  unfold newton
  rw [Finset.prod_ne_zero_iff]
  intro h hh
  rw [sub_ne_zero]
  intro he
  exact hinj h (Finset.mem_range.mp hh) (op_injective (hpos i) (hpos h) he)

/-! ### Values -/

variable {Ω : Type*} [NormedField Ω] [Algebra K Ω]

theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction K) {β : Ω}
    (hf : ∀ i ∈ s, Summable (fun n => algebraMap K Ω (f i n) * β ^ n)) :
    ev (∑ i ∈ s, f i) β = ∑ i ∈ s, ev (f i) β := by
  unfold ev
  simp_rw [finset_sum_apply, map_sum, Finset.sum_mul]
  exact (hasSum_sum fun i hi => (hf i hi).hasSum).tsum_eq

/-- `W_i(β^n) = Σ_{j ≤ i} Σ_d (T_i-T_0)⋯(T_i-T_{j-1})[d] · U_j(β^{n d})`. -/
theorem ev_W_expand [CompleteSpace Ω] {q : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (i : ℕ)
    {β : Ω} (hβ : ‖β‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ev (W q (T i) : ArithmeticFunction K) (β ^ n) =
      ∑ j ∈ range (i + 1), ∑ d ∈ (letters_newton (K := K) T hT i j).1.toFinset,
        algebraMap K Ω ((newton T i j : ArithmeticFunction K) d) *
          ev (U q T j : ArithmeticFunction K) (β ^ (n * d)) := by
  have hβn : ‖β ^ n‖ < 1 := norm_pow_lt hβ hn
  rw [back_newton (by omega) T i, ev_sum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ev_mul_of_suppIn (letters_newton T hT i j).suppIn _ _ (fun d _ hd =>
      (polyBounded_U hq T j).summable (norm_pow_lt hβn hd))]
    simp_rw [← pow_mul]
  · intro j _
    exact ((polyBounded_U hq T j).mul_of_suppIn (letters_newton T hT i j).suppIn).summable hβn

end CandidateII.Mixed
