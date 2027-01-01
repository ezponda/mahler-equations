import CandidateI.Increments
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Lemma `incrementtests` for every sufficiently large `n`

`CandidateI.Increments.incrementtests` (agent LB) gives the printed conclusion of
Lemma `incrementtests` only for the orders `p^n` with `u_p ∣ n` (`n = k u_p`), where
`u_p = v_0` is the `X_p`-exponent of the extreme exponent. The printed lemma claims
every large `n`; the printed proof handles `n ∉ v_0 ℤ` inside Lemma `edgedetection`.

This module removes the restriction by a different route (ALTERNATIVE): a dilation.
Given `n`, put `e = u_p - (n mod u_p)` (so `1 ≤ e ≤ u_p` and `u_p ∣ n + e`) and
`F_i = V(p^e) f_i = f_i(z^(p^e))`.

* `F_i` satisfies the hypotheses of the stable theorem with numerators `X_p^e N_i`
  (`opCommutes`, `expression_V`), the same operator `1 - X_p U`, the same cone, and the
  same `FastList` condition (`fastList_X_pow`: `X_p` is prime and does not divide
  `1 - X_p U`).
* For `ξ` primitive of order `p^n` choose `t` with `t^(p^e) = ξ`
  (`extractPrimePower`); `t` is primitive of order `p^(n+e)` (`primitive_of_pow`), and
  `Δ_t F_i = V(p^e)(Δ_ξ f_i)` (`increment_V`).
* Applying `V(p^e)` to `∑ A_i Δ_ξ f_i = A_0` gives `∑ A_i(z^(p^e)) Δ_t F_i = A_0(z^(p^e))`,
  with degrees multiplied by `p^e ≤ β^e` (`β = exp r > p`). Hence `deg A_i < δ β^n`
  gives `deg A_i(z^(p^e)) < δ β^(n+e)`, and the stable statement at the order
  `p^(n+e)`, `n + e = (⌊n/u_p⌋ + 1) u_p`, forces `A_i(z^(p^e)) = 0`, so `A_i = 0`.

`δ` is the minimum and `n₀` is `u_p (max + 1)` of the finitely many constants for
`e ≤ u_p`.

Setting: as in `CandidateI.Increments` (the stable one: one operator `1 - X_p U`, cone,
`FastList`), not the printed list `f_*` of largest slope with (SE).
-/

set_option autoImplicit false
open ArticleI MvPolynomial Real I4Contacto
open scoped Classical

namespace CandidateI.IncrementsAll
noncomputable section

variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

/-- `V d` of a polynomial is the expanded polynomial. -/
theorem V_poly {d : ℕ} (hd : 0 < d) (A : Polynomial K) :
    V d (A : Series) = ((Polynomial.expand K d A : Polynomial K) : Series) := by
  rw [Vexpand hd.ne']
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_expand]
  simp only [Polynomial.coeff_coe, Polynomial.coeff_expand hd]

theorem V_mul_poly {d : ℕ} (hd : 0 < d) (A : Polynomial K) (F : Series) :
    V d ((A : Series) * F) = ((Polynomial.expand K d A : Polynomial K) : Series) * V d F := by
  rw [← V_poly hd, Vexpand hd.ne', Vexpand hd.ne', Vexpand hd.ne', map_mul]

theorem V_sub {d : ℕ} (hd : 0 < d) (f h : Series) : V d (f - h) = V d f - V d h := by
  rw [Vexpand hd.ne', Vexpand hd.ne', Vexpand hd.ne', map_sub]

theorem constantCoeff_V {d : ℕ} (hd : 0 < d) (f : Series) :
    PowerSeries.constantCoeff (V d f) = PowerSeries.constantCoeff f := by
  rw [Vexpand hd.ne', PowerSeries.constantCoeff_expand]

/-- Increments commute with dilation: `Δ_t (V d f) = V d (Δ_g f)` when `t^d = g`. -/
theorem increment_V {p d : ℕ} (hd : 0 < d) (t g : Rot p) (h : t ^ d = g) (f : Series) :
    increment (V d f) t = V d (increment f g) := by
  rw [increment, increment, rotateDilate t hd, h, V_sub hd]

theorem index_single (x : S) (e : ℕ) : index S (Finsupp.single x e) = x.val ^ e := by
  rw [index, Finset.prod_eq_single x]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

theorem opX_pow (x : S) (e : ℕ) (h : Series) : applyOp S (X x ^ e) h = V (x.val ^ e) h := by
  rw [X_pow_eq_monomial, opMonomial, index_single]

/-- Dilating a normal-form expression by `p^e` multiplies its numerators by `X_p^e`. -/
theorem expression_V (hs : PrimeSet S) (x : S) (e : ℕ) (N : L → MvPolynomial S K) :
    V (x.val ^ e) (expression S L N) = expression S L (fun a => X x ^ e * N a) := by
  have hd : x.val ^ e ≠ 0 := pow_ne_zero _ (hs _ x.property).ne_zero
  unfold expression
  rw [Vexpand hd, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Vexpand hd, opMul hs _ _ (basisZero _), opX_pow]

/-- `X_p` does not divide `1 - X_p U`, so `1 - X_p U ∣ X_p^e Y` gives `1 - X_p U ∣ Y`. -/
theorem dvd_of_dvd_X_pow_mul (x : S) (U : MvPolynomial S K) (e : ℕ) :
    ∀ Y : MvPolynomial S K, (1 - X x * U) ∣ X x ^ e * Y → (1 - X x * U) ∣ Y := by
  have pr : Prime (X x : MvPolynomial S K) := MvPolynomial.X_prime
  have nd : ¬ (X x : MvPolynomial S K) ∣ 1 - X x * U := by
    intro hd
    have h1 : (X x : MvPolynomial S K) ∣ 1 - X x * U + X x * U :=
      dvd_add hd (dvd_mul_right (X x) U)
    rw [sub_add_cancel] at h1
    exact pr.not_isUnit (isUnit_of_dvd_one h1)
  induction e with
  | zero => intro Y h; simpa using h
  | succ e ih =>
    intro Y h
    apply ih
    obtain ⟨W, hW⟩ := h
    have hx : (X x : MvPolynomial S K) ∣ (1 - X x * U) * W := by
      rw [← hW, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨W', rfl⟩ := (pr.dvd_or_dvd hx).resolve_left nd
    refine ⟨W', ?_⟩
    apply mul_left_cancel₀ pr.ne_zero
    rw [pow_succ'] at hW
    linear_combination hW

theorem fastList_X_pow (x : S) (W : WeightFn S) (U : MvPolynomial S K)
    (N : ι → L → MvPolynomial S K) (e : ℕ) (fast : FastList x W (1 - X x * U) N) :
    FastList x W (1 - X x * U) (fun i a => X x ^ e * N i a) := by
  intro w hw B sl h
  apply fast w hw B sl
  intro a
  apply dvd_of_dvd_X_pow_mul x U e
  have h' : (1 - X x * U) ∣ B * ∑ i, w i • (X x ^ e * N i a) := h a
  have eq : B * ∑ i, w i • (X x ^ e * N i a) = X x ^ e * (B * ∑ i, w i • N i a) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    ring
  rwa [eq] at h'

/-- A `p^e`-th root of a primitive root of order `p^n`, `n ≥ 1`, is primitive of
order `p^(n+e)`. -/
theorem primitive_of_pow {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M] {t g : M}
    {n e : ℕ} (hn : 0 < n) (h : t ^ (p ^ e) = g) (prim : IsPrimitiveRoot g (p ^ n)) :
    IsPrimitiveRoot t (p ^ (n + e)) := by
  have one : t ^ (p ^ (n + e)) = 1 := by
    have : p ^ (n + e) = p ^ e * p ^ n := by ring
    rw [this, pow_mul, h, prim.pow_eq_one]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨one, fun l hl => ?_⟩
  have od : orderOf t ∣ p ^ (n + e) := orderOf_dvd_of_pow_eq_one one
  obtain ⟨j, _, hj'⟩ := (Nat.dvd_prime_pow hp).1 od
  have hj : j = n + e := by
    by_contra hne
    have hlt : j ≤ n + e - 1 := by omega
    have t1 : t ^ (p ^ (n + e - 1)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hj']
      exact Nat.pow_dvd_pow p hlt
    have g1 : g ^ (p ^ (n - 1)) = 1 := by
      rw [← h, ← pow_mul, ← pow_add]
      have : e + (n - 1) = n + e - 1 := by omega
      rw [this]
      exact t1
    have d1 := (prim.pow_eq_one_iff_dvd _).1 g1
    have le1 := Nat.le_of_dvd (pow_pos hp.pos _) d1
    have lt1 := Nat.pow_lt_pow_right hp.one_lt (show n - 1 < n by omega)
    omega
  rw [← hj, ← hj']
  exact orderOf_dvd_of_pow_eq_one hl

/-- **Lemma `incrementtests`, printed quantifiers, every sufficiently large `n`.**
Same setting and hypotheses as `CandidateI.Increments.incrementtests`; the orders `p^n`
are arbitrary (`n ≥ n₀`). Here `β = exp r`. -/
theorem incrementtests_all (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : Rot x.val,
      IsPrimitiveRoot (rootVal x.val g) (x.val ^ n) →
      ∀ (A : ι → Polynomial K) (A₀ : Polynomial K),
        (∀ i, ((A i).natDegree : ℝ) < δ * Real.exp r ^ n) →
        ((A₀.natDegree : ℝ) < δ * Real.exp r ^ n) →
        ∑ i, (A i : Series) * increment (f i) g = (A₀ : Series) →
        (∀ i, A i = 0) ∧ A₀ = 0 := by
  have pp : x.val.Prime := hs _ x.property
  have dpos (e : ℕ) : 0 < x.val ^ e := pow_pos pp.pos e
  have each (e : ℕ) := CandidateI.Increments.incrementtests hs x u r slope wu px U
    (fun i a => X x ^ e * N i a) (fun i => V (x.val ^ e) (f i))
    (fun i => by rw [constantCoeff_V (dpos e), z i])
    (fun i => by rw [opCommutes hs _ (dpos e), eq i, expression_V hs x e])
    cone (fastList_X_pow x _ U N e fast)
  choose δ hδ m hm using each
  let E := Finset.range (u x + 1)
  have ne : E.Nonempty := ⟨0, by simp [E]⟩
  let δ₀ := E.inf' ne δ
  have δ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff ne).2 fun e _ => hδ e
  let M := E.sup m
  refine ⟨δ₀, δ₀pos, u x * (M + 1), ?_⟩
  intro n hn g prim A A₀ hA hA₀ rel
  -- the exponent `e` and the multiple `k u_p = n + e`
  set q := n / u x with hq
  set e := u x - n % u x with he
  have h1 : u x * q + n % u x = n := Nat.div_add_mod n (u x)
  have h2 : n % u x < u x := Nat.mod_lt n px
  have heE : e ∈ E := by simp only [E, Finset.mem_range]; omega
  have hk : (q + 1) * u x = n + e := by
    rw [add_mul, one_mul, mul_comm q]
    generalize u x * q = P at h1 ⊢
    omega
  have hMq : M ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le px]
    have : u x * (M + 1) = M * u x + u x := by ring
    omega
  have hkm : q + 1 ≥ m e := by
    have := Finset.le_sup (f := m) heE
    omega
  have npos : 0 < n := by
    have : 0 < u x * (M + 1) := Nat.mul_pos px (Nat.succ_pos _)
    omega
  -- the root `t` with `t^(p^e) = g`
  obtain ⟨t, ht⟩ := extractPrimePower pp g e
  have primt : IsPrimitiveRoot (rootVal x.val t) (x.val ^ ((q + 1) * u x)) := by
    rw [hk]
    exact primitive_of_pow pp npos (by rw [← map_pow, ht]) prim
  -- the dilated identity
  have rel' : ∑ i, ((Polynomial.expand K (x.val ^ e) (A i) : Polynomial K) : Series) *
      increment (V (x.val ^ e) (f i)) t =
      ((Polynomial.expand K (x.val ^ e) A₀ : Polynomial K) : Series) := by
    have hsum : V (x.val ^ e) (∑ i, (A i : Series) * increment (f i) g) =
        ∑ i, ((Polynomial.expand K (x.val ^ e) (A i) : Polynomial K) : Series) *
          increment (V (x.val ^ e) (f i)) t := by
      rw [Vexpand (dpos e).ne' (∑ i, (A i : Series) * increment (f i) g), map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Vexpand (dpos e).ne', V_mul_poly (dpos e), increment_V (dpos e) t g ht]
    rw [← hsum, rel, V_poly (dpos e)]
  -- degree bounds
  have xr : (x.val : ℝ) < Real.exp r := by
    have xpos : (0 : ℝ) < x.val := by exact_mod_cast pp.pos
    calc (x.val : ℝ) = Real.exp (Real.log x.val) := (Real.exp_log xpos).symm
      _ < Real.exp r := Real.exp_lt_exp.mpr slope
  have dle : ((x.val ^ e : ℕ) : ℝ) ≤ Real.exp r ^ e := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) xr.le e
  have dpos' : (0 : ℝ) < ((x.val ^ e : ℕ) : ℝ) := by exact_mod_cast dpos e
  have δle : δ₀ ≤ δ e := Finset.inf'_le δ heE
  have bound (P : Polynomial K) (hP : (P.natDegree : ℝ) < δ₀ * Real.exp r ^ n) :
      ((Polynomial.expand K (x.val ^ e) P).natDegree : ℝ) < δ e * Real.exp r ^ ((q + 1) * u x) := by
    rw [Polynomial.natDegree_expand, hk, pow_add, Nat.cast_mul]
    have ep : (0 : ℝ) < Real.exp r ^ n := by positivity
    have h3 : (P.natDegree : ℝ) < δ e * Real.exp r ^ n :=
      hP.trans_le (mul_le_mul_of_nonneg_right δle ep.le)
    calc (P.natDegree : ℝ) * ((x.val ^ e : ℕ) : ℝ) < δ e * Real.exp r ^ n * ((x.val ^ e : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right h3 dpos'
      _ ≤ δ e * Real.exp r ^ n * Real.exp r ^ e :=
          mul_le_mul_of_nonneg_left dle (by have := hδ e; positivity)
      _ = δ e * (Real.exp r ^ n * Real.exp r ^ e) := by ring
  obtain ⟨zA, zA₀⟩ := hm e (q + 1) hkm t primt (fun i => Polynomial.expand K (x.val ^ e) (A i))
    (Polynomial.expand K (x.val ^ e) A₀) (fun i => bound (A i) (hA i)) (bound A₀ hA₀) rel'
  exact ⟨fun i => (Polynomial.expand_eq_zero (dpos e)).mp (zA i),
    (Polynomial.expand_eq_zero (dpos e)).mp zA₀⟩

end
end CandidateI.IncrementsAll
