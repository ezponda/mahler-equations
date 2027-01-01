import CandidateII.Zeros.Setting

/-!
# The transport matrix of values (Article II, Section 6)

`P_b = merged a h b` is the sum over the words of length `h` with product of letters `b` of the products of
weights (Section 6.2). The transport matrix `T_h(x)` sends `e_n` to `∑_b P_b(x^n) e_{nb}`.

* `transportRow a x h n` is this row, `transportMap a x h` the linear map on finitely supported rows.
* `stepMap_row`: `T_{h+1}(x)` is `T_h(x)` followed by one step at `x^{q^h}`.
* `transportMap_stable`: Theorem 6.1 for rows of values: at any depth `H` with `Bound a H`, a row with
  labels prime to `q` is killed by `T_h(x)`, `h ≥ H`, exactly when it is killed by `T_H(x)`.
* `value_formula`: `F(x^n)` in terms of the values at depth `h`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II229 II230 Finset Filter
open scoped Classical

section Rows
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M) (x : K)

/-- `p ↦ ∑_b p_b(x^n) e_{nb}`, additive in the family of polynomials `p`. -/
def rowHom (n : ℕ) : (ℕ →₀ Polynomial K) →+ (ℕ →₀ K) :=
  Finsupp.liftAddHom (fun b => (Finsupp.singleAddHom (n * b)).comp
    (Polynomial.evalRingHom (x ^ n)).toAddMonoidHom)

theorem rowHom_single (n b : ℕ) (P : Polynomial K) :
    rowHom x n (Finsupp.single b P) = Finsupp.single (n * b) (P.eval (x ^ n)) := by
  simp [rowHom]

theorem rowHom_eq_sum (n : ℕ) (p : ℕ →₀ Polynomial K) :
    rowHom x n p = ∑ b ∈ p.support, Finsupp.single (n * b) ((p b).eval (x ^ n)) := by
  conv_lhs => rw [← Finsupp.sum_single p]
  rw [Finsupp.sum, map_sum]
  exact sum_congr rfl (fun b _ => rowHom_single x n b (p b))

/-- The row of label `n` of the transport matrix `T_h(x)`: `∑_b P_b(x^n) e_{nb}`. -/
def transportRow (h n : ℕ) : ℕ →₀ K := rowHom x n (merged a h)

theorem transportRow_apply (h : ℕ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    transportRow a x h n k = if n ∣ k then (merged a h (k / n)).eval (x ^ n) else 0 := by
  rw [transportRow, rowHom_eq_sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  split
  · next hd =>
    obtain ⟨c, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left c hn, sum_eq_single c]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (Nat.eq_of_mul_eq_mul_left hn e))]
    · intro hc
      rw [ite_eq_left rfl, Finsupp.notMem_support_iff.mp hc, Polynomial.eval_zero]
  · next hd =>
    refine sum_eq_zero (fun b _ => ite_eq_right (fun e => hd ⟨b, e.symm⟩))

theorem transportRow_mul (h : ℕ) {n : ℕ} (hn : 0 < n) (b : ℕ) :
    transportRow a x h n (n * b) = (merged a h b).eval (x ^ n) := by
  rw [transportRow_apply a x h hn, ite_eq_left (dvd_mul_right n b), Nat.mul_div_cancel_left b hn]

theorem transportRow_zero (n : ℕ) : transportRow a x 0 n = Finsupp.single n 1 := by
  rw [transportRow, merged, rowHom_single, mul_one, Polynomial.eval_one]

/-- The transport `T_h(x)` on finitely supported rows `u = ∑ u_n e_n`. -/
def transportMap (h : ℕ) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) := Finsupp.linearCombination K (transportRow a x h)

/-- One step at the point `x^{q^h}`: `e_n ↦ ∑_d a_d(x^{q^h n}) e_{nd}`. -/
def stepMap (h : ℕ) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K (fun n => ∑ d ∈ a.S, Finsupp.single (n * d) ((a.A d).eval (x ^ (q ^ h * n))))

theorem transportMap_single (h n : ℕ) (c : K) :
    transportMap a x h (Finsupp.single n c) = c • transportRow a x h n :=
  Finsupp.linearCombination_single K c n

theorem stepMap_single (h n : ℕ) (c : K) : stepMap a x h (Finsupp.single n c) =
    ∑ d ∈ a.S, Finsupp.single (n * d) (c * (a.A d).eval (x ^ (q ^ h * n))) := by
  rw [stepMap, Finsupp.linearCombination_single, smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]

/-- `T_{h+1}(x)` is `T_h(x)` followed by the step at `x^{q^h}`, on basis rows. -/
theorem stepMap_row (h n : ℕ) :
    stepMap a x h (transportRow a x h n) = transportRow a x (h + 1) n := by
  have e : transportRow a x (h + 1) n = ∑ b ∈ (merged a h).support ×ˢ a.S,
      Finsupp.single (n * (b.1 * b.2)) ((product a h (merged a h) b).eval (x ^ n)) := by
    rw [transportRow, merged, map_sum]
    exact sum_congr rfl (fun b _ => rowHom_single x n _ _)
  rw [e, sum_product, transportRow, rowHom_eq_sum, map_sum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [stepMap_single]
  refine sum_congr rfl (fun d _ => ?_)
  rw [product, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
    ← pow_mul, mul_assoc n b d]
  congr 4
  ring

theorem transportMap_succ (h : ℕ) :
    transportMap a x (h + 1) = (stepMap a x h).comp (transportMap a x h) := by
  apply Finsupp.lhom_ext
  intro n c
  rw [LinearMap.comp_apply, transportMap_single, transportMap_single, map_smul, stepMap_row]

theorem transportMap_zero : transportMap a x 0 = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro n c
  rw [transportMap_single, transportRow_zero, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem transportMap_apply (h : ℕ) (u : ℕ →₀ K) (k : ℕ) :
    transportMap a x h u k = ∑ n ∈ u.support, u n * transportRow a x h n k := by
  rw [transportMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem stepMap_apply (h : ℕ) (v : ℕ →₀ K) (k : ℕ) :
    stepMap a x h v k = ∑ p ∈ (v.support ×ˢ a.S).filter (fun p => p.1 * p.2 = k),
      v p.1 * (a.A p.2).eval (x ^ (q ^ h * p.1)) := by
  rw [stepMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, sum_filter,
    sum_product]
  refine sum_congr rfl (fun n _ => ?_)
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [Finsupp.single_apply]
  split <;> simp

/-- The labels of the row are positive and prime to `q`. -/
def ValidRow (q : ℕ) (u : ℕ →₀ K) : Prop := ∀ n ∈ u.support, 0 < n ∧ n.Coprime q

theorem validRow_step (h : ℕ) {v : ℕ →₀ K} (hv : ValidRow q v) : ValidRow q (stepMap a x h v) := by
  intro k hk
  rw [Finsupp.mem_support_iff, stepMap_apply] at hk
  obtain ⟨⟨n, d⟩, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨hnd, e⟩ := mem_filter.mp hp
  obtain ⟨hn, hd⟩ := mem_product.mp hnd
  rw [← e]
  exact ⟨Nat.mul_pos (hv n hn).1 (a.pm.trans_le (a.bounds d hd).1), (hv n hn).2.mul_left (a.cop d hd)⟩

theorem validRow_transport (h : ℕ) {u : ℕ →₀ K} (hu : ValidRow q u) :
    ValidRow q (transportMap a x h u) := by
  induction h with
  | zero => rwa [transportMap_zero, LinearMap.id_apply]
  | succ h ih =>
    rw [transportMap_succ, LinearMap.comp_apply]
    exact validRow_step a x h ih

/-- The supports of the successive images of a row, as a run of `Core/Transport191.lean`. -/
def valueRun (u : ℕ →₀ K) (hu : ValidRow q u) : II191.Run K q m M where
  letters := a.S
  lo := a.lo
  hi := a.hi
  bounds := a.bounds
  pm := a.pm
  pq := a.pq
  S h := (transportMap a x h u).support
  valid h n hn := validRow_transport a x h hu n hn
  term h p := transportMap a x h u p.1 * (a.A p.2).eval (x ^ (q ^ h * p.1))
  bad d h n := 0 < n ∧ (a.A d).eval (x ^ (q ^ h * n)) = 0
  pivot h n d hn _ hb := mul_ne_zero (Finsupp.mem_support_iff.mp hn)
    (fun e => hb ⟨(validRow_transport a x h hu n hn).1, e⟩)
  next h k := by
    rw [Finsupp.mem_support_iff, transportMap_succ, LinearMap.comp_apply, stepMap_apply]

/-- **Theorem 6.1 for rows of values.** If `Bound a H`, then a row with labels prime to `q` is killed by
`T_h(x)`, `h ≥ H`, exactly when it is killed by `T_H(x)`, at every point `x`. -/
theorem transportMap_stable [Algebra K ℂ] (hx : disk x) {H : ℕ} (bound : Bound a H) {u : ℕ →₀ K}
    (hu : ValidRow q u) {h : ℕ} (hh : H ≤ h) :
    transportMap a x h u = 0 ↔ transportMap a x H u = 0 := by
  let R := valueRun a x u hu
  have bad (d i j) (e : R.bad d i j) : 0 < j ∧ (algebraMap K ℂ x) ^ (q ^ i * j) ∈ zeros a d := by
    obtain ⟨pj, e⟩ := e
    refine ⟨pj, by rw [norm_pow]; exact pow_pos hx.1 _, by
      rw [norm_pow]; exact pow_lt_one₀ hx.1.le hx.2 (Nat.mul_pos (pow_pos a.pq i) pj).ne', ?_⟩
    rw [← map_pow, Polynomial.eval_map_apply, e, map_zero]
  have ctl : R.Control H := by
    rcases bound with e | e | ⟨p, s, k, L, U, C, hp, pd, pl, ul, lo, hi, pairs, cap, rfl⟩
    · exact Or.inl (fun i j h => by have y := (bad _ _ _ h).2; simp [e] at y)
    · exact Or.inr (Or.inl (fun i j h => by have y := (bad _ _ _ h).2; simp [e] at y))
    exact R.controlOfZeros (zeros a) _ hx.1 hx.2 bad hp pd pl ul lo hi pairs cap
  simpa only [R, valueRun, Finsupp.support_eq_empty] using R.theorem61 ctl h hh

/-- If a row is killed by `T_H(x)`, then it is killed at every larger depth (no bound needed). -/
theorem transportMap_mono {H h : ℕ} (hh : H ≤ h) {u : ℕ →₀ K} (z : transportMap a x H u = 0) :
    transportMap a x h u = 0 := by
  induction hh with
  | refl => exact z
  | step _ ih => rw [transportMap_succ, LinearMap.comp_apply, ih, map_zero]

/-- Multiplying all labels by `c` carries the transport at `x^c` to the transport at `x`. -/
theorem transportRow_scale (h c n : ℕ) :
    transportRow a x h (c * n) = (transportRow a (x ^ c) h n).mapDomain (c * ·) := by
  rw [transportRow, transportRow, rowHom_eq_sum, rowHom_eq_sum, Finsupp.mapDomain_finsetSum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [Finsupp.mapDomain_single, pow_mul, mul_assoc]

theorem transportMap_scale (h c : ℕ) (u : ℕ →₀ K) :
    transportMap a x h (u.mapDomain (c * ·)) = (transportMap a (x ^ c) h u).mapDomain (c * ·) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [Finsupp.mapDomain_add, map_add, hu, hv, map_add, Finsupp.mapDomain_add]
  | single n y =>
    rw [Finsupp.mapDomain_single, transportMap_single, transportMap_single, transportRow_scale,
      Finsupp.mapDomain_smul]

end Rows

section Values
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q m M : ℕ} (e : Equation K q m M)

/-- The transported input: the sum of the first `h` inputs along the words. -/
def offsetAt (x : K) (h : ℕ) : K := off e.a e.P x h 0

/-- **The values at depth `h`.** If the values `F(x^{q^h k})`, `(k,q) = 1`, are algebraically independent (which
gives their convergence), then `F(x^n) = c + ∑_b P_b(x^n) F(x^{q^h n b})`, with `c` the transported input. -/
theorem value_formula [IsAlgClosed K] {x : K} (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0)) (n : Lab q) :
    jets e.f (x ^ n.val) 0 = algebraMap K ℂ (offsetAt e (x ^ n.val) h) +
      ∑ b ∈ (merged e.a h).support, algebraMap K ℂ ((merged e.a h b).eval (x ^ n.val)) *
        jets e.f (x ^ (q ^ h * (n.val * b))) 0 := by
  set y := x ^ n.val with hydef
  have hy : disk y := power hx _ n.property.1
  have key : atVal (algebraMap K ℂ y) e.f (algebraMap K ℂ (offsetAt e y h) +
      ∑ b ∈ (merged e.a h).support, algebraMap K ℂ ((merged e.a h b).eval y) *
        jets e.f (x ^ (q ^ h * (n.val * b))) 0) := by
    have ex := expansion e.a e.f e.b e.eq h
    conv => arg 2; rw [ex]
    apply atVal.add
    · simp only [offset, offsetAt, off, map_sum, map_mul, total]
      apply atVal.sum
      intro r _
      apply atVal.sum
      intro b hb
      have p := Nat.mul_pos (pow_pos e.a.pq r) (II229.valid e.a r b hb).1
      rw [II230.sub, dite_eq_left p.ne']
      have hv := valProduct y (merged e.a r b) 0 _ p.ne' e.b
        (fun i => algebraMap K ℂ (II222.source e.P (y ^ (q ^ r * b)) i))
        (fun i => by
          rw [← map_pow]
          exact II222.input e.P e.b e.rat e.reg _ (power hy _ p) i)
      exact hv
    · rw [total]
      apply atVal.sum
      intro b hb
      have hv := II229.valid e.a h b hb
      have p := Nat.mul_pos (pow_pos e.a.pq h) hv.1
      rw [II230.sub, dite_eq_left p.ne']
      apply (atVal.poly y _).mul
      apply atVal.expandAt
      let k : Lab q := ⟨n.val * b, Nat.mul_pos n.property.1 hv.1, n.property.2.mul_left hv.2.1⟩
      have pt : (algebraMap K ℂ y) ^ (q ^ h * b) = algebraMap K ℂ (x ^ (q ^ h * (n.val * b))) := by
        rw [hydef, map_pow, map_pow, ← pow_mul]
        congr 1
        ring
      rw [pt]
      refine ⟨?_, rfl⟩
      apply Summable.norm
      by_contra ht
      exact ai.ne_zero k (tsum_eq_zero_of_not_summable ht)
  exact key.2

end Values

section General
variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- An affine relation with coefficients in `k` between algebraically independent numbers is trivial. -/
theorem affine_relation_trivial {ι : Type} {v : ι → E} (ai : AlgebraicIndependent k v) (u : ι →₀ k) (c : k)
    (rel : ∑ i ∈ u.support, algebraMap k E (u i) * v i = algebraMap k E c) : u = 0 := by
  let p : MvPolynomial ι k :=
    ∑ i ∈ u.support, MvPolynomial.C (u i) * MvPolynomial.X i - MvPolynomial.C c
  have hp : MvPolynomial.aeval v p = 0 := by
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, rel, sub_self]
  have p0 : p = 0 := (algebraicIndependent_iff.mp ai) p hp
  ext i
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) p0
  simp only [p, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_C] at hc
  rw [ite_eq_right (fun h => by simpa using congrArg (fun f : ι →₀ ℕ => f i) h), sub_zero] at hc
  by_cases hi : i ∈ u.support
  · rw [sum_eq_single_of_mem i hi (fun j _ hj => by
      rw [ite_eq_right (fun h => hj ((Finsupp.single_left_inj one_ne_zero).mp h)), mul_zero])] at hc
    simpa using hc
  · simpa using Finsupp.notMem_support_iff.mp hi

end General

end CandidateII.Zeros
