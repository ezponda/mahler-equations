import CandidateI.Thin.ConsBase

/-!
# Corollary `steps` (Corollary 9.5, "Several bases"): the trace computation

Article I, `papers/I/thin.tex`, Corollary `steps` and its proof. Let `b_1, …, b_m ≥ 2` and `p` a
prime such that the `b_i` not divisible by `p` are powers of one integer `c`. If every supported
dilation of a list has the form `f ∏ b_i^{k_i}` with `f` in a finite set of positive integers
(in the printed corollary, `f = n`, the index of the dilate `(θ^j F_l)(z^n)`), then the trace at
`p` lies in `{x(c)}`, and is empty if `p` divides every `b_i`; hence Theorem `thin` applies.

* `xvec_prod_mem`: `x(∏ b_i^{k_i})` is a convex combination of the `x(b_i)` (the formula for
  `x(ss')` in the proof of Lemma `thininv`).
* `limSupport_sub_hull`: limit points lie in the convex hull.
* `hull_trace`: a point of the hull with vanishing `p`-coordinate is `x(c)`.
* `trace_steps`: the trace statement of the corollary, for every list with that support.
* `steps_of_thin`, `steps_of_thin_all`: the conclusion, from `Theorem92AC`, resp. `Theorem92`.

Not formalized here: the identification of the symbols of `(θ^j F_l)(z^n)` (Corollaries `scalar`
and `jetcor`, and `V_n` multiplying a symbol by `X^{ν(n)}`), which gives the support hypothesis.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet}

theorem xvec_pow (c : ℕ) {e : ℕ} (he : e ≠ 0) : Fam.xvec S (c ^ e) = Fam.xvec S c := by
  funext ℓ
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
  simp only [Fam.xvec]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_pow, mul_assoc, mul_div_mul_left _ _ he']

/-- `x(∏ b_i^{k_i}) = ∑ w_i x(b_i)` with `w_i = k_i log b_i / log ∏ b_i^{k_i}`. -/
theorem xvec_prod_eq {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) (k : Fin m → ℕ) (hk : k ≠ 0) :
    0 < Real.log ((∏ i, b i ^ k i : ℕ) : ℝ) ∧
    Fam.xvec S (∏ i, b i ^ k i) = ∑ i, ((k i : ℝ) * Real.log (b i : ℝ) /
      Real.log ((∏ i, b i ^ k i : ℕ) : ℝ)) • Fam.xvec S (b i) := by
  have hb0 : ∀ i, b i ≠ 0 := fun i => by have := hb i; omega
  have hlogb : ∀ i, 0 < Real.log (b i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))
  have hlog : Real.log ((∏ i, b i ^ k i : ℕ) : ℝ) = ∑ i, (k i : ℝ) * Real.log (b i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by
      exact_mod_cast pow_ne_zero (k i) (hb0 i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hpos : 0 < Real.log ((∏ i, b i ^ k i : ℕ) : ℝ) := by
    rw [hlog]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    refine Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hlogb j).le)
      ⟨i, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (hlogb i)⟩
  refine ⟨hpos, ?_⟩
  funext ℓ
  have hfac : (∏ i, b i ^ k i).factorization (ℓ : ℕ) =
      ∑ i, k i * (b i).factorization (ℓ : ℕ) := by
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hb0 i)), Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  simp only [Fam.xvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfac, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hlogb i).ne'
  have h2 := hpos.ne'
  rw [Nat.cast_mul]
  field_simp

theorem xvec_prod_mem {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) (k : Fin m → ℕ) (hk : k ≠ 0) :
    Fam.xvec S (∏ i, b i ^ k i) ∈ convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) := by
  obtain ⟨hpos, e⟩ := xvec_prod_eq (S := S) b hb k hk
  have hlogb : ∀ i, 0 < Real.log (b i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hlogb i).le) hpos.le) ?_
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hb0 : ∀ i, b i ≠ 0 := fun i => by have := hb i; omega
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', Nat.cast_prod, Real.log_prod (fun i _ => by
      exact_mod_cast pow_ne_zero (k i) (hb0 i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

/-- Limit points of `x(s)` along products of the `b_i` lie in the convex hull of the `x(b_i)`. -/
theorem limSupport_sub_hull {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {T : Set ℕ}
    (hT : ∀ t ∈ T, ∃ k : Fin m → ℕ, t = ∏ i, b i ^ k i) :
    Fam.limSupport S T ⊆ convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) := by
  intro y hy
  have hC : IsClosed (convexHull ℝ (Set.range fun i => Fam.xvec S (b i))) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  have hmem : Fam.xvec S ⁻¹' convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) ∈
      Filter.atTop ⊓ Filter.principal T := by
    refine Filter.mem_inf_of_inter (Filter.Ici_mem_atTop 2) (Filter.mem_principal_self T) ?_
    rintro t ⟨h2, ht⟩
    obtain ⟨k, rfl⟩ := hT t ht
    have hk : k ≠ 0 := by
      rintro rfl
      simp only [Set.mem_Ici, Pi.zero_apply, pow_zero, Finset.prod_const_one] at h2
      omega
    exact xvec_prod_mem b hb k hk
  have := ClusterPt.mem_closure_of_mem (F := Filter.map (Fam.xvec S) (Filter.atTop ⊓
    Filter.principal T)) hy _ (Filter.mem_map.mpr hmem)
  rwa [hC.closure_eq] at this

/-- Points of the convex hull, as explicit convex combinations. -/
theorem hull_sub {m : ℕ} (v : Fin m → (S → ℝ)) :
    convexHull ℝ (Set.range v) ⊆
      {y | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ y = ∑ i, w i • v i} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num,
      by simp, ?_⟩
    simp [ite_smul]
  · rintro x ⟨w, hw0, hw1, rfl⟩ y ⟨w', hw0', hw1', rfl⟩ a c ha hc hac
    refine ⟨fun i => a * w i + c * w' i, fun i => add_nonneg (mul_nonneg ha (hw0 i))
      (mul_nonneg hc (hw0' i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1', mul_one,
        mul_one, hac]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_smul, mul_smul, mul_smul]

/-- A point of the hull with vanishing `p`-coordinate is `x(c)`, and some `b_i` is prime
to `p`. -/
theorem hull_trace {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (pp : p.Prime) (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) {y : S → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range fun i => Fam.xvec S (b i))) (hy0 : y ⟨p, hp⟩ = 0) :
    y = Fam.xvec S c ∧ ∃ i, ¬ p ∣ b i := by
  obtain ⟨w, hw0, hw1, rfl⟩ := hull_sub _ hy
  have hlogb : ∀ i, 0 < Real.log (b i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))
  have hxp : ∀ i, 0 ≤ Fam.xvec S (b i) ⟨p, hp⟩ := fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast pp.one_lt.le)))
      (hlogb i).le
  have hsum : ∑ i, w i * Fam.xvec S (b i) ⟨p, hp⟩ = 0 := by
    rw [← hy0, Finset.sum_apply]
    rfl
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw0 i) (hxp i))).mp hsum
  have hw : ∀ i, p ∣ b i → w i = 0 := by
    intro i hi
    have hpos : 0 < Fam.xvec S (b i) ⟨p, hp⟩ := by
      have hb0 : b i ≠ 0 := by have := hb i; omega
      refine div_pos (mul_pos ?_ (Real.log_pos (by exact_mod_cast pp.one_lt))) (hlogb i)
      exact Nat.cast_pos.mpr (pp.factorization_pos_of_dvd hb0 hi)
    rcases mul_eq_zero.mp (hz i (Finset.mem_univ _)) with h | h
    · exact h
    · exact absurd h hpos.ne'
  have hx : ∀ i, w i • Fam.xvec S (b i) = w i • Fam.xvec S c := by
    intro i
    by_cases hi : p ∣ b i
    · rw [hw i hi, zero_smul, zero_smul]
    · obtain ⟨e, he⟩ := hc i hi
      have he0 : e ≠ 0 := by
        rintro rfl
        have := hb i
        rw [he, pow_zero] at this
        omega
      rw [he, xvec_pow c he0]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => hx i, ← Finset.sum_smul, hw1, one_smul]
  · by_contra h
    have h' : ∀ i, p ∣ b i := fun i => by_contra fun hi => h ⟨i, hi⟩
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => hw i (h' i)
    rw [hw1] at this
    exact one_ne_zero this

/-- **Corollary `steps`, the trace.** If every supported dilation of the list is
`(∏ b_i^{k_i}) f` with `f ∈ F`, a finite set of positive integers, the trace at `p` is contained
in `{x(c)}`, and is empty when `p` divides every `b_i`. -/
theorem trace_steps (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f) :
    trace A p ⊆ {Fam.xvec S c} ∧ ((∀ i, p ∣ b i) → trace A p = ∅) := by
  have sub : trace A p ⊆ {y | y = Fam.xvec S c ∧ ∃ i, ¬ p ∣ b i} := by
    rintro y ⟨hy, hy0⟩
    rw [limitingSupport_eq] at hy
    have h1 : Fam.limSupport S (listSupport A) ⊆
        Fam.limSupport S (Set.range fun k : Fin m → ℕ => ∏ i, b i ^ k i) := by
      refine Fam.limSupport_sub_mul S hs hF fun t ht => ?_
      obtain ⟨f, hf, k, rfl⟩ := hA t ht
      exact ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩
    have h2 := limSupport_sub_hull (S := S) b hb (T := Set.range fun k : Fin m → ℕ =>
      ∏ i, b i ^ k i) (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩) (h1 hy)
    exact hull_trace b hb hp (hs p hp) c hc h2 (hy0 hp)
  refine ⟨fun y hy => (sub hy).1, fun hall => ?_⟩
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨i, hi⟩ := (sub hy).2
  exact hi (hall i)

theorem trace_steps_finite (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f) :
    (trace A p).Finite :=
  (Set.finite_singleton _).subset (trace_steps hs A b hb hp c hc F hF hA).1

/-- **Corollary `steps`, (a) and (c)**, from `Theorem92AC`, for every list with the support of
the corollary, at every place `v` of every number field with `|α|_v < 1`. -/
theorem steps_of_thin (thin : Theorem92AC) (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : I → I4Descenso.evaluationField v) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    PartA φ A α y ∧ PartC φ A α y :=
  thin S hs L I A reg p (hs p hp) (trace_steps_finite hs A b hb hp c hc F hF hA) E v φ α nz lt y hy

/-- **Corollary `steps`, (a), (b) and (c)**, from `Theorem92`. -/
theorem steps_of_thin_all (thin : Theorem92) (hs : PrimeSet S) {L : Labels} {I : Type}
    [Fintype I] (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : I → I4Descenso.evaluationField v) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y :=
  thin S hs L I A reg p (hs p hp) (trace_steps_finite hs A b hb hp c hc F hF hA) E v φ α nz lt y hy

end
end CandidateI.Thin.Cons
