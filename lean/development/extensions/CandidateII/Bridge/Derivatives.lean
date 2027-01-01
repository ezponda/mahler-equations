import Core.Apps204
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Euler derivatives and ordinary derivatives of the values (Article II, Section 1)

The formal Main Theorem of Article II takes the values of the Euler derivatives `θ^j f`,
`θ = z d/dz`. The abstract and the sentence after Corollary 1.2 speak of ordinary derivatives.

* `fn f` is the function `z ↦ ∑' n, f_n z^n` on the complex plane (the sum on the open unit disc when
  `Disc f`: absolute convergence at every point of the disc).
* `iteratedDeriv_fn`: on the disc the `j`-th derivative of `fn f` is the sum of the `j`-th formal
  derivative.
* `euler_value`: `(θ^j f)(w) = ∑_{i ≤ j} S(j,i) w^i f^{(i)}(w)` with the Stirling numbers of the second
  kind `S(j,i)`; the diagonal coefficient is `w^j`.
* `triangular_iff`: two families indexed by `ι × ℕ` related by triangular matrices over the base
  field with nonzero diagonal are algebraically independent together, also in the presence of a
  further family `e`.
* `derivatives_iff`: the equivalence for any family of series and any nonzero points of `K`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

/-! ### Triangular changes -/

section Triangular

variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- For finite families, independence passes to a family that generates the first one. -/
theorem transfer {ι : Type} [Finite ι] (x y : ι → E) (h : AlgebraicIndependent k x)
    (hy : ∀ i, x i ∈ Algebra.adjoin k (Set.range y)) : AlgebraicIndependent k y := by
  let S := Algebra.adjoin k (Set.range y)
  let u : ι → S := fun i => ⟨x i, hy i⟩
  let v : ι → S := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hu : AlgebraicIndependent k u := AlgebraicIndependent.of_comp S.val h
  have top : Algebra.adjoin k (Set.range v) = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective S.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, S.range_val]
    rfl
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) S :=
    ⟨fun a => isAlgebraic_algebraMap (A := S)
      (⟨a, by rw [top]; trivial⟩ : Algebra.adjoin k (Set.range v))⟩
  have hv := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k v hu.cardinalMk_le_trdeg
  exact hv.1.map' (f := S.val) (show Function.Injective S.val from Subtype.val_injective)

variable {κ ι : Type} (e : κ → E) (x y : ι × ℕ → E) (c : ι → ℕ → ℕ → k)

/-- Independence of a family indexed by `κ ⊕ ι × ℕ` follows from that of its finite boxes. -/
theorem of_boxes (h : ∀ (s : Finset κ) (t : Finset ι) (N : ℕ), AlgebraicIndependent k
      (Sum.elim (fun a : s => e a.val) (fun u : t × Fin N => x (u.1.val, u.2.val)))) :
    AlgebraicIndependent k (Sum.elim e x) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let F := hT.toFinset
  let s : Finset κ := F.biUnion (fun z => Sum.elim (fun a => {a}) (fun _ => ∅) z)
  let t : Finset ι := F.biUnion (fun z => Sum.elim (fun _ => ∅) (fun u => {u.1}) z)
  let N : ℕ := F.sup (Sum.elim (fun _ => 0) (fun u => u.2 + 1))
  have hs : ∀ a, Sum.inl a ∈ T → a ∈ s := fun a ha =>
    Finset.mem_biUnion.mpr ⟨Sum.inl a, hT.mem_toFinset.mpr ha, by simp⟩
  have ht : ∀ u, Sum.inr u ∈ T → u.1 ∈ t := fun u hu =>
    Finset.mem_biUnion.mpr ⟨Sum.inr u, hT.mem_toFinset.mpr hu, by simp⟩
  have hN : ∀ u, Sum.inr u ∈ T → u.2 < N := fun u hu =>
    Nat.lt_of_succ_le (Finset.le_sup (f := Sum.elim (fun _ => 0) (fun u : ι × ℕ => u.2 + 1))
      (hT.mem_toFinset.mpr hu))
  let g : T → s ⊕ (t × Fin N) := fun z => match z with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, hs a ha⟩
    | ⟨Sum.inr u, hu⟩ => Sum.inr (⟨u.1, ht u hu⟩, ⟨u.2, hN u hu⟩)
  have hg : Function.Injective g := by
    rintro ⟨a | u, ha⟩ ⟨b | v, hb⟩ hab
    · simpa [g] using hab
    · simp [g] at hab
    · simp [g] at hab
    · have := Sum.inr.inj hab
      simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at this
      exact Subtype.ext (congrArg Sum.inr (Prod.ext this.1 this.2))
  convert (h s t N).comp g hg using 1
  funext z
  rcases z with ⟨a | u, hz⟩ <;> rfl

/-- **Triangular change.** If `x (a, j) = ∑_{i ≤ j} c a j i • y (a, i)` with nonzero diagonal, then
`x` is algebraically independent, together with `e`, exactly when `y` is. -/
theorem triangular_iff_with
    (h : ∀ a j, x (a, j) = ∑ i ∈ Finset.range (j + 1), c a j i • y (a, i))
    (hd : ∀ a j, c a j j ≠ 0) :
    AlgebraicIndependent k (Sum.elim e x) ↔ AlgebraicIndependent k (Sum.elim e y) := by
  have box (z : ι × ℕ → E) (hz : AlgebraicIndependent k (Sum.elim e z))
      (s : Finset κ) (t : Finset ι) (N : ℕ) : AlgebraicIndependent k
      (Sum.elim (fun a : s => e a.val) (fun u : t × Fin N => z (u.1.val, u.2.val))) := by
    have hi : Function.Injective (Sum.map (fun a : s => a.val)
        (fun u : t × Fin N => (u.1.val, u.2.val))) := by
      refine Sum.map_injective.mpr ⟨Subtype.val_injective, ?_⟩
      rintro ⟨a, i⟩ ⟨b, j⟩ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Subtype.ext hab.1) (Fin.ext hab.2)
    have := hz.comp _ hi
    rwa [Sum.elim_comp_map] at this
  constructor
  · intro hx
    refine of_boxes e y (fun s t N => transfer _ _ (box x hx s t N) ?_)
    rintro (a | ⟨a, j⟩)
    · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
    · simp only [Sum.elim_inr]
      rw [h]
      refine Subalgebra.sum_mem _ (fun i hi => Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _)
      exact ⟨Sum.inr (a, ⟨i, by have := Finset.mem_range.mp hi; omega⟩), rfl⟩
  · intro hy
    refine of_boxes e x (fun s t N => transfer _ _ (box y hy s t N) ?_)
    rintro (a | ⟨a, ⟨j, hj⟩⟩)
    · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
    · simp only [Sum.elim_inr]
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have e1 : y (a.val, j) = (c a j j)⁻¹ •
            (x (a.val, j) - ∑ i ∈ Finset.range j, c a j i • y (a.val, i)) := by
          rw [h, Finset.sum_range_succ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hd a j),
            one_smul]
        rw [e1]
        refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin ?_)
          (Subalgebra.sum_mem _ (fun i hi => Subalgebra.smul_mem _ ?_ _))) _
        · exact ⟨Sum.inr (a, ⟨j, hj⟩), rfl⟩
        · exact ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)

/-- The triangular change without a further family. -/
theorem triangular_iff
    (h : ∀ a j, x (a, j) = ∑ i ∈ Finset.range (j + 1), c a j i • y (a, i))
    (hd : ∀ a j, c a j j ≠ 0) : AlgebraicIndependent k x ↔ AlgebraicIndependent k y := by
  have key := triangular_iff_with (Empty.elim : Empty → E) x y c h hd
  have red (z : ι × ℕ → E) :
      AlgebraicIndependent k (Sum.elim (Empty.elim : Empty → E) z) ↔ AlgebraicIndependent k z := by
    rw [← algebraicIndependent_equiv (Equiv.emptySum Empty (ι × ℕ))]
    have : z ∘ (Equiv.emptySum Empty (ι × ℕ)) = Sum.elim (Empty.elim : Empty → E) z := by
      funext u
      rcases u with u | u
      · exact u.elim
      · rfl
    rw [this]
  rwa [red, red] at key

end Triangular

/-! ### Values of the derivatives -/

section Values
open PowerSeries II105 II107

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

/-- The function `z ↦ ∑' n, f_n z^n`. -/
def fn (f : PowerSeries K) (z : ℂ) : ℂ := ∑' n : ℕ, algebraMap K ℂ (coeff n f) * z ^ n

/-- Absolute convergence on the open unit disc. -/
def Disc (f : PowerSeries K) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n : ℕ => ‖algebraMap K ℂ (coeff n f) * z ^ n‖)

omit [CharZero K] in
theorem hasSum_derivative {f : PowerSeries K} (hf : Disc f) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => algebraMap K ℂ (coeff n (derivative f)) * z ^ n) (deriv (fn f) z) := by
  obtain ⟨R, h1, h2⟩ := exists_between hz
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h1
  have hs := hf (R : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hR.le])
  have key := Complex.hasSum_deriv_of_summable_norm
    (F := fun (n : ℕ) (w : ℂ) => algebraMap K ℂ (coeff n f) * w ^ n) (U := Metric.ball 0 R) hs
    (fun n => ((differentiable_id.pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have : ‖w‖ ≤ R := by simpa using (Metric.mem_ball.mp hw).le
      gcongr)
    (show z ∈ Metric.ball 0 R by simpa using h1)
  have key2 := (hasSum_nat_add_iff' 1).mpr key
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, deriv_const', sub_zero] at key2
  have key3 : HasSum (fun n : ℕ => deriv (fun w : ℂ => algebraMap K ℂ (coeff (n + 1) f) * w ^ (n + 1)) z)
      (deriv (fn f) z) := key2
  convert key3 using 1
  funext n
  rw [deriv_const_mul _ (differentiableAt_id.pow _)]
  simp only [coeff_derivative, map_mul, map_add, map_natCast, map_one, deriv_pow_field, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel]
  ring

omit [CharZero K] in
theorem disc_derivative {f : PowerSeries K} (hf : Disc f) : Disc (derivative f) :=
  fun _ hz => (hasSum_derivative hf hz).summable.norm

omit [CharZero K] in
theorem disc_iterate {f : PowerSeries K} (hf : Disc f) (j : ℕ) :
    Disc ((fun g : PowerSeries K => derivative g)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact disc_derivative ih

omit [CharZero K] in
/-- On the disc the ordinary derivative is the sum of the formal derivative. -/
theorem deriv_fn {f : PowerSeries K} (hf : Disc f) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (fn f) z = fn (derivative f) z :=
  (hasSum_derivative hf hz).tsum_eq.symm

omit [CharZero K] in
/-- On the disc the `j`-th ordinary derivative is the sum of the `j`-th formal derivative. -/
theorem iteratedDeriv_fn {f : PowerSeries K} (hf : Disc f) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv j (fn f) z = fn ((fun g : PowerSeries K => derivative g)^[j] f) z := by
  induction j generalizing z with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', ← deriv_fn (disc_iterate hf j) hz]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
      with w hw
    exact ih (by simpa using hw)

omit [CharZero K] [Algebra K ℂ] in
/-- `θ^j f = ∑_{i ≤ j} S(j,i) z^i f^{(i)}` for formal series. -/
theorem theta_eq_sum (f : PowerSeries K) (j : ℕ) :
    theta^[j] f = ∑ i ∈ Finset.range (j + 1), (Polynomial.C (Nat.stirlingSecond j i : K) *
      Polynomial.X ^ i).toPowerSeries * (fun g : PowerSeries K => derivative g)^[i] f := by
  ext n
  rw [coeff_theta_iterate, map_sum]
  have step (i : ℕ) : coeff n ((Polynomial.C (Nat.stirlingSecond j i : K) *
      Polynomial.X ^ i).toPowerSeries * (fun g : PowerSeries K => derivative g)^[i] f) =
      (Nat.stirlingSecond j i * n.descFactorial i : ℕ) * coeff n f := by
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, mul_assoc,
      coeff_C_mul]
    by_cases h : i ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [coeff_X_pow_mul]
      have := coeff_iterate_derivative f i m
      rw [show (fun g : PowerSeries K => derivative g)^[i] f = (⇑(derivative (R := K)))^[i] f from rfl,
        this, Nat.add_descFactorial_eq_ascFactorial]
      push_cast
      ring
    · rw [Nat.descFactorial_of_lt (by omega), coeff_X_pow_mul', ite_eq_right h]
      simp
  simp_rw [step]
  rw [← Finset.sum_mul]
  have := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n j
  rw [← Nat.cast_pow, this, Nat.cast_sum]

/-- The value of `θ^j f` at `w` in terms of the ordinary derivatives of the function at `w`. -/
theorem euler_value {f : PowerSeries K} (hf : Disc f) (j : ℕ) {β : K}
    (hβ : ‖algebraMap K ℂ β‖ < 1) :
    fn (theta^[j] f) (algebraMap K ℂ β) = ∑ i ∈ Finset.range (j + 1),
      ((Nat.stirlingSecond j i : K) * β ^ i) • iteratedDeriv i (fn f) (algebraMap K ℂ β) := by
  rw [theta_eq_sum]
  have h := atVal.sum (z := algebraMap K ℂ β) (Finset.range (j + 1))
    (fun i => (Polynomial.C (Nat.stirlingSecond j i : K) * Polynomial.X ^ i).toPowerSeries *
      (fun g : PowerSeries K => derivative g)^[i] f)
    (fun i => ((Nat.stirlingSecond j i : K) * β ^ i) • iteratedDeriv i (fn f) (algebraMap K ℂ β))
    (fun i _ => by
      have h1 := atVal.poly β (Polynomial.C (Nat.stirlingSecond j i : K) * Polynomial.X ^ i)
      have h2 : atVal (algebraMap K ℂ β) ((fun g : PowerSeries K => derivative g)^[i] f)
          (iteratedDeriv i (fn f) (algebraMap K ℂ β)) :=
        ⟨disc_iterate hf i _ hβ, (iteratedDeriv_fn hf i hβ).symm⟩
      have h3 := h1.mul h2
      rw [Algebra.smul_def]
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        using h3)
  exact h.2

/-- **Euler and ordinary derivatives.** For any family of series convergent on the disc and any
nonzero points `β i ∈ K` of the disc, the values of all Euler derivatives are algebraically
independent over `K`, together with a further family `e`, exactly when the values of all ordinary
derivatives are. -/
theorem derivatives_iff_with {κ ι : Type} (e : κ → ℂ) (f : ι → PowerSeries K) (β : ι → K)
    (hf : ∀ i, Disc (f i)) (h0 : ∀ i, β i ≠ 0) (h1 : ∀ i, ‖algebraMap K ℂ (β i)‖ < 1) :
    AlgebraicIndependent K (Sum.elim e
        (fun u : ι × ℕ => fn (theta^[u.2] (f u.1)) (algebraMap K ℂ (β u.1)))) ↔
      AlgebraicIndependent K (Sum.elim e
        (fun u : ι × ℕ => iteratedDeriv u.2 (fn (f u.1)) (algebraMap K ℂ (β u.1)))) :=
  triangular_iff_with e _ _ (fun a j i => (Nat.stirlingSecond j i : K) * β a ^ i)
    (fun a j => euler_value (hf a) j (h1 a))
    (fun a j => by
      rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
      exact pow_ne_zero _ (h0 a))

/-- `derivatives_iff_with` without a further family. -/
theorem derivatives_iff {ι : Type} (f : ι → PowerSeries K) (β : ι → K)
    (hf : ∀ i, Disc (f i)) (h0 : ∀ i, β i ≠ 0) (h1 : ∀ i, ‖algebraMap K ℂ (β i)‖ < 1) :
    AlgebraicIndependent K
        (fun u : ι × ℕ => fn (theta^[u.2] (f u.1)) (algebraMap K ℂ (β u.1))) ↔
      AlgebraicIndependent K
        (fun u : ι × ℕ => iteratedDeriv u.2 (fn (f u.1)) (algebraMap K ℂ (β u.1))) :=
  triangular_iff _ _ (fun a j i => (Nat.stirlingSecond j i : K) * β a ^ i)
    (fun a j => euler_value (hf a) j (h1 a))
    (fun a j => by
      rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
      exact pow_ne_zero _ (h0 a))

end Values

end CandidateII.Bridge
