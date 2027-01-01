import CandidateI.Trace.NoCover
import CandidateI.Trace.TwoDirections
import CandidateI.Thin.TraceFace

/-!
# Three bases: why the earlier criteria do not apply

Article I, `thin.tex`, the paragraph "Three bases" after Remark `thinscope`, and two sentences of
points (1) and (4) of that remark. `Trace.NoCover.three_bases` has the symbol `1/Δ`,
`Δ = 1 - X_2X_3 - X_2X_5 - X_3X_5`, its support, the triangle `Λ`, the three traces and the absence
of a strict cover. Here:

* `bound_comparison`: the comparison of the bounds in point (1) of the remark;
* `cross_costs`: the costs `0.317…`, `0.226…`, `0.120…`;
* `three_bases_criteria`: the determinant `-2`, the uniqueness of `6^i 10^j 15^l`, the multinomial
  coefficient, and the first two bullets of the paragraph: the hypotheses of Corollary 8.3, of
  Theorem A(1), of the common-prime paragraph and of Theorem 2.8 all fail;
* `products_but_one`: the same for `m ≥ 3` primes and the `m` products of all but one of them, the
  last sentences of the paragraph.

For Theorem 2.8 the dilations are those of the print, `s_j = b^{j²} (b'b'')^j`. The valuations at
`p` and at `q` exclude condition (iii) for all the bases `b_i` at once, so the choice of one base for
infinitely many `j` is not needed.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.ThreeBases
noncomputable section

open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover
open CandidateI.Trace.NoCover CandidateI.Trace.TwoDirections

/-! ### The comparison in Remark 9.4 (1) -/

/-- **Remark 9.4 (1), last sentence**: `h exp(C₂ (log log h)^a) = o(h^{1+ε})` for every `ε > 0`.
Uses: none. Difference: none (`C₂` and `a` are any real numbers). -/
theorem bound_comparison (C₂ a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun h : ℝ => h * Real.exp (C₂ * Real.log (Real.log h) ^ a)) =o[Filter.atTop]
      fun h : ℝ => h ^ (1 + ε) := by
  have h1 : (fun x : ℝ => C₂ * Real.log x ^ a) =o[Filter.atTop] fun x : ℝ => x := by
    have h := (isLittleO_log_rpow_rpow_atTop a one_pos).const_mul_left C₂
    simpa only [Real.rpow_one] using h
  have h2 := (h1.comp_tendsto Real.tendsto_log_atTop).bound (half_pos hε)
  have h3 := (tendsto_order.mp (tendsto_rpow_neg_atTop (half_pos hε))).2
  refine Asymptotics.isLittleO_iff.mpr fun δ hδ => ?_
  filter_upwards [h2, h3 δ hδ, Filter.eventually_ge_atTop 1] with h b d g
  have pos : 0 < h := lt_of_lt_of_le one_pos g
  have l : 0 ≤ Real.log h := Real.log_nonneg g
  have b' : C₂ * Real.log (Real.log h) ^ a ≤ ε / 2 * Real.log h := by
    refine (le_abs_self _).trans ?_
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg l] using b
  have e : Real.exp (C₂ * Real.log (Real.log h) ^ a) ≤ h ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos pos, mul_comm (Real.log h)]
    exact Real.exp_le_exp.mpr b'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc h * Real.exp (C₂ * Real.log (Real.log h) ^ a) ≤ h * h ^ (ε / 2) :=
        mul_le_mul_of_nonneg_left e pos.le
    _ = h ^ (-(ε / 2)) * h ^ (1 + ε) := by
        rw [← Real.rpow_add pos, show -(ε / 2) + (1 + ε) = 1 + ε / 2 by ring, Real.rpow_add pos,
          Real.rpow_one]
    _ ≤ δ * h ^ (1 + ε) := mul_le_mul_of_nonneg_right d.le (by positivity)

/-! ### The three costs of Remark 9.4 (4) -/

theorem lam_le_of_pow {i j : three} (h : j ≠ i) {m n : ℕ} (hn : 0 < n)
    (hp : (i : ℕ) ^ m ≤ (j : ℕ) ^ n) : lam i ≤ 5 * (n : ℝ) / (5 * n + m) := by
  refine (lam_le h).trans ?_
  have li := Fam.prime_pos three_prime i
  have lj := Fam.prime_pos three_prime j
  have h1 : (m : ℝ) * Real.log (i : ℕ) ≤ n * Real.log (j : ℕ) := by
    rw [← Real.log_pow, ← Real.log_pow]
    refine Real.log_le_log (pow_pos (by exact_mod_cast (three_prime i i.2).pos) _) ?_
    exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Remark 9.4 (4), the three costs** `1 - λ_i`: `0.317…` at `2`, `0.226…` at `3` and `0.120…` at
`5`. Uses: none. -/
theorem cross_costs :
    (0.317 ≤ 1 - lam p2 ∧ 1 - lam p2 < 0.318) ∧ (0.226 ≤ 1 - lam p3 ∧ 1 - lam p3 < 0.227) ∧
      (0.120 ≤ 1 - lam p5 ∧ 1 - lam p5 < 0.121) := by
  have hs := three_prime
  have l2 : 5 * ((31 : ℕ) : ℝ) / (5 * (31 : ℕ) + (72 : ℕ)) ≤ lam p2 :=
    le_lam hs ⟨p3, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · exact absurd rfl hj
      · norm_num
      · norm_num
  have l3 : 5 * ((15 : ℕ) : ℝ) / (5 * (15 : ℕ) + (22 : ℕ)) ≤ lam p3 :=
    le_lam hs ⟨p2, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · norm_num
      · exact absurd rfl hj
      · norm_num
  have l5 : 5 * ((16 : ℕ) : ℝ) / (5 * (16 : ℕ) + (11 : ℕ)) ≤ lam p5 :=
    le_lam hs ⟨p2, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact absurd rfl hj
  have u2 : lam p2 ≤ 5 * ((28 : ℕ) : ℝ) / (5 * (28 : ℕ) + (65 : ℕ)) :=
    lam_le_of_pow (j := p5) (by simp) (by norm_num) (by norm_num)
  have u3 : lam p3 ≤ 5 * ((13 : ℕ) : ℝ) / (5 * (13 : ℕ) + (19 : ℕ)) :=
    lam_le_of_pow (j := p5) (by simp) (by norm_num) (by norm_num)
  have u5 : lam p5 ≤ 5 * ((22 : ℕ) : ℝ) / (5 * (22 : ℕ) + (15 : ℕ)) :=
    lam_le_of_pow (j := p3) (by simp) (by norm_num) (by norm_num)
  norm_num at l2 l3 l5 u2 u3 u5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith

/-! ### Valuations of a dilation -/

variable {S : Alphabet}

theorem index_fac (hs : PrimeSet S) (a : S →₀ ℕ) (p : S) :
    (index S a).factorization (p : ℕ) = a p := by
  have h : Fam.dil S a = index S a := Finsupp.prod_fintype a _ fun _ => pow_zero _
  rw [← h]
  exact TraceTest.factorization_dil hs a p

theorem dvd_index (hs : PrimeSet S) (a : S →₀ ℕ) (p : S) : (p : ℕ) ∣ index S a ↔ a p ≠ 0 := by
  rw [(hs p p.2).dvd_iff_one_le_factorization (indexPos hs a).ne', index_fac hs, Nat.one_le_iff_ne_zero]

theorem xvec_nonneg (b : ℕ) (p : S) : 0 ≤ Fam.xvec S b p :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Real.log_natCast_nonneg _)

/-! ### Theorem 2.8 does not apply -/

/-- Let `p, q, r ∈ S` be distinct and let `T` contain dilations `s_j`, `j = 0, 1, …`, with
`ν_p(s_j) = N j`, `N ≥ 1`, and `ν_q(s_j), ν_r(s_j) ≥ j²`. Then `T` does not satisfy the hypothesis of
Theorem 2.8 for `p, q`, whatever the constants and the bases. -/
theorem face_fails (hs : PrimeSet S) {T : Set ℕ} {p q r : S} (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) {N : ℕ} (hN : 1 ≤ N)
    (mem : ∀ j : ℕ, ∃ a : S →₀ ℕ, index S a ∈ T ∧ a p = N * j ∧ j ^ 2 ≤ a q ∧ j ^ 2 ≤ a r)
    {c Γ : ℝ} (hc : 0 < c) {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ T,
      (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log (p : ℕ) ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  intro h
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have lp := Fam.prime_pos hs p
  have cl : 0 < c * Real.log 2 := mul_pos hc l2
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt ((|Γ| + N * Real.log (p : ℕ)) / (c * Real.log 2))
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt |Γ|
  let B := ∑ i, (b i).factorization q
  obtain ⟨j, hj⟩ : ∃ j, j = j₀ + j₁ + ⌊Γ⌋₊ + N * B + 1 := ⟨_, rfl⟩
  have j1 : 1 ≤ j := by omega
  have j1' : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have hG : |Γ| < j := hj₁.trans_le (by exact_mod_cast (by omega : j₁ ≤ j))
  obtain ⟨a, ha, ap, aq, ar⟩ := mem j
  have pos : 0 < index S a := indexPos hs a
  rcases h _ ha with h1 | h2 | ⟨i, u, k, u1, uG, e⟩
  · -- condition (i)
    rw [index_fac hs, index_fac hs] at h1
    have dv := Finset.prod_dvd_prod_of_subset _ _ (fun x : S => (x : ℕ) ^ a x)
      (Finset.subset_univ ({p, q, r} : Finset S))
    rw [Finset.prod_insert (by simp [pq, pr]), Finset.prod_insert (by simp [qr]),
      Finset.prod_singleton] at dv
    have le : (p : ℕ) ^ a p * ((q : ℕ) ^ a q * (r : ℕ) ^ a r) ≤ index S a := Nat.le_of_dvd pos dv
    have big : j < (r : ℕ) ^ a r :=
      calc j ≤ j ^ 2 := Nat.le_self_pow two_ne_zero j
        _ ≤ a r := ar
        _ < 2 ^ a r := Nat.lt_two_pow_self
        _ ≤ (r : ℕ) ^ a r := Nat.pow_le_pow_left (hs r r.2).two_le _
    have hD : (0 : ℝ) < ((p : ℕ) : ℝ) ^ a p * ((q : ℕ) : ℝ) ^ a q :=
      mul_pos (pow_pos (by exact_mod_cast (hs p p.2).pos) _)
        (pow_pos (by exact_mod_cast (hs q q.2).pos) _)
    rw [div_le_iff₀ hD] at h1
    have le' : ((p : ℕ) : ℝ) ^ a p * (((q : ℕ) : ℝ) ^ a q * ((r : ℕ) : ℝ) ^ a r) ≤ index S a := by
      exact_mod_cast le
    have big' : (j : ℝ) < ((r : ℕ) : ℝ) ^ a r := by exact_mod_cast big
    have lt := mul_lt_mul_of_pos_right (((le_abs_self Γ).trans_lt hG).trans big') hD
    nlinarith
  · -- condition (ii)
    rw [index_fac hs, ap] at h2
    have dv := Finset.dvd_prod_of_mem (fun x : S => (x : ℕ) ^ a x) (Finset.mem_univ q)
    have le : 2 ^ j ^ 2 ≤ index S a :=
      ((Nat.pow_le_pow_left (hs q q.2).two_le _).trans
        (Nat.pow_le_pow_right (hs q q.2).pos aq)).trans (Nat.le_of_dvd pos dv)
    have ls : (j : ℝ) ^ 2 * Real.log 2 ≤ Real.log (index S a) := by
      have h := Real.log_le_log (by positivity) (by exact_mod_cast le : (2 : ℝ) ^ j ^ 2 ≤ index S a)
      rw [Real.log_pow] at h
      exact_mod_cast h
    have h3 := (div_lt_iff₀ cl).mp hj₀
    have h4 : |Γ| + N * Real.log (p : ℕ) < j * (c * Real.log 2) :=
      h3.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j₀ ≤ j)) cl.le)
    have h5 := mul_lt_mul_of_pos_left h4 (by linarith : (0 : ℝ) < j)
    have h6 := mul_le_mul_of_nonneg_left ls hc.le
    have h7 : Γ ≤ j * |Γ| := (le_abs_self Γ).trans (le_mul_of_one_le_left (abs_nonneg _) j1')
    push_cast at h2
    nlinarith
  · -- condition (iii)
    have fac : ∀ x : S, a x = u.factorization x + k * (b i).factorization x := by
      intro x
      rw [← index_fac hs a x, e, Nat.factorization_mul (by omega)
        (pow_ne_zero _ (by have := hb i; omega)), Nat.factorization_pow]
      rfl
    have hu : ∀ x : ℕ, u.factorization x ≤ ⌊Γ⌋₊ := fun x =>
      (Nat.factorization_lt x (by omega)).le.trans (Nat.le_floor uG)
    have hB : (b i).factorization q ≤ B :=
      Finset.single_le_sum (f := fun i => (b i).factorization q) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have fp := fac p
    have fq := fac q
    rw [ap] at fp
    have up := hu p
    have uq := hu q
    have hjN : j ≤ N * j := Nat.le_mul_of_pos_left _ hN
    rcases Nat.eq_zero_or_pos ((b i).factorization p) with z | z
    · rw [z, mul_zero, add_zero] at fp
      omega
    · have hk : k ≤ N * j := (Nat.le_mul_of_pos_right k z).trans (by omega)
      have h1 : k * (b i).factorization q ≤ N * j * B := Nat.mul_le_mul hk hB
      have h2 : j * (⌊Γ⌋₊ + N * B + 1) ≤ j * j := Nat.mul_le_mul_left _ (by omega)
      have h3 : ⌊Γ⌋₊ ≤ j * ⌊Γ⌋₊ := Nat.le_mul_of_pos_left _ j1
      nlinarith

/-! ### Corollary 8.3 and Theorem A(1) do not apply -/

/-- `Λ` contains three points `x_k`, each of them the only point of `Λ` with a certain coordinate
equal to zero. Such a set lies in no segment with ends of nonnegative coordinates. -/
theorem not_segment {P κ : Type} {Λ : Set (P → ℝ)} {u w : P → ℝ} (hu : ∀ p, 0 ≤ u p)
    (hw : ∀ p, 0 ≤ w p) (x : κ → P → ℝ) (p : κ → P) (mem : ∀ k, x k ∈ Λ)
    (zero : ∀ k, x k (p k) = 0) (only : ∀ k, ∀ y ∈ Λ, y (p k) = 0 → y = x k) {k₀ k₁ k₂ : κ}
    (h01 : x k₀ ≠ x k₁) (h02 : x k₀ ≠ x k₂) (h12 : x k₁ ≠ x k₂) : ¬ Λ ⊆ segment ℝ u w := by
  intro sub
  have ends : ∀ k l, x l ≠ x k → x k = u ∨ x k = w := by
    intro k l hkl
    obtain ⟨a, b, ha, hb, hab, e⟩ := sub (mem k)
    rcases ha.eq_or_lt with a0 | a0
    · refine Or.inr ?_
      rw [← e, ← a0, show b = 1 by linarith, zero_smul, one_smul, zero_add]
    rcases hb.eq_or_lt with b0 | b0
    · refine Or.inl ?_
      rw [← e, ← b0, show a = 1 by linarith, zero_smul, one_smul, add_zero]
    exfalso
    have z : a * u (p k) + b * w (p k) = 0 := by
      have h := congrFun e (p k)
      rw [zero k] at h
      simpa using h
    have h1 := mul_nonneg ha (hu (p k))
    have h2 := mul_nonneg hb (hw (p k))
    have u0 : u (p k) = 0 := (mul_eq_zero.mp (by linarith : a * u (p k) = 0)).resolve_left a0.ne'
    have w0 : w (p k) = 0 := (mul_eq_zero.mp (by linarith : b * w (p k) = 0)).resolve_left b0.ne'
    obtain ⟨a', b', -, -, -, e'⟩ := sub (mem l)
    refine hkl (only k _ (mem l) ?_)
    rw [← e']
    simp [u0, w0]
  rcases ends k₀ k₁ h01.symm with h0 | h0 <;> rcases ends k₁ k₀ h01 with h1 | h1 <;>
    rcases ends k₂ k₀ h02 with h2 | h2 <;>
    first
      | exact h01 (h0.trans h1.symm)
      | exact h02 (h0.trans h2.symm)
      | exact h12 (h1.trans h2.symm)

/-- `Λ` lies in no segment with ends of nonnegative coordinates. -/
def Spread {L : Labels} {I : Type} (A : I → L → RowRing S) : Prop :=
  ∀ u w : S → ℝ, (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ w p) → ¬ limitingSupport A ⊆ segment ℝ u w

/-- The hypothesis of Corollary 8.3 fails: every common denominator `Q` with `Q(0) = 1`, in
particular the least one, has a support spanning at least three dimensions. -/
theorem denominator_dim (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (sp : Spread A) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N) :
    3 ≤ Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) := by
  by_contra! h
  rcases scope_two hs A Q one num (by omega) with ⟨-, -, e⟩ | ⟨a, -, -, -, -, h, -⟩ |
    ⟨a, a', -, -, -, -, -, -, -, -, -, h, -⟩
  · refine sp 0 0 (fun _ => le_rfl) (fun _ => le_rfl) ?_
    rw [e]
    exact Set.empty_subset _
  · refine sp _ _ (xvec_nonneg (index S a)) (xvec_nonneg (index S a)) ?_
    rw [segment_same]
    exact h
  · exact sp _ _ (xvec_nonneg _) (xvec_nonneg _) h

/-- The hypothesis of Theorem A(1) fails: in every equation `P(V) F = R` with `P ≠ 0` and an allowed
`R`, over any prime alphabet, the differences of exponents of `P` span at least three dimensions. -/
theorem equation_dim {L : Labels} (A : Unit → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (hs : PrimeSet S) (sp : Spread A) {F : Series}
    (hF : F = action hs (A ())) (h0 : PowerSeries.constantCoeff F = 0) {T : Alphabet}
    (hT : PrimeSet T) (P : MvPolynomial T K) (hP : P ≠ 0) (hr : AllowedRHS (applyOp T P F)) :
    3 ≤ Module.finrank ℚ (Width.diffSpace fun _ : Unit => P) := by
  by_contra! h
  have sym : Symbols (fun _ : Unit => F) S L A := ⟨reg, hs, fun _ => hF⟩
  rcases scope_A1 hT (fun _ : Unit => P) (fun _ => hP) (f := fun _ => F) (fun _ => h0)
    (fun _ => hr) (by omega) with e | ⟨b, -, h⟩ | ⟨b, b', -, -, h⟩
  · refine sp 0 0 (fun _ => le_rfl) (fun _ => le_rfl) ?_
    rw [e S L A sym]
    exact Set.empty_subset _
  · refine sp _ _ (xvec_nonneg b) (xvec_nonneg b) ?_
    rw [segment_same]
    exact (h S L A sym).1
  · exact sp _ _ (xvec_nonneg b) (xvec_nonneg b') (h S L A sym).1

/-- The hypothesis of the common-prime paragraph fails when the trace at `p` is not empty. -/
theorem common_fails {L : Labels} {I : Type} (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    (ne : (trace A p).Nonempty) {c Γ : ℝ} (hc : 0 < c) :
    ¬ ∀ s ∈ listSupport A, c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p := by
  intro h
  rw [(Scope.trace_common A hp hc h).2] at ne
  exact Set.not_nonempty_empty ne

/-! ### The coefficients -/

section Multinomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Pascal's rule for the multinomial coefficients. -/
theorem multinomial_rec (n : κ → ℕ) (hn : n ≠ 0) :
    Nat.multinomial univ n =
      ∑ k, if n k = 0 then 0 else Nat.multinomial univ (Function.update n k (n k - 1)) := by
  have key : ∀ k, (∏ q, (n q).factorial) *
      (if n k = 0 then 0 else Nat.multinomial univ (Function.update n k (n k - 1))) =
      n k * (∑ q, n q - 1).factorial := by
    intro k
    by_cases h : n k = 0
    · rw [ite_eq_left h, h, mul_zero, zero_mul]
    rw [ite_eq_right h]
    have off : ∀ q ∈ univ.erase k, Function.update n k (n k - 1) q = n q := fun q hq =>
      Function.update_of_ne (Finset.ne_of_mem_erase hq) _ _
    have sum : ∑ q, Function.update n k (n k - 1) q = ∑ q, n q - 1 := by
      have off' : ∑ q ∈ univ.erase k, Function.update n k (n k - 1) q = ∑ q ∈ univ.erase k, n q :=
        Finset.sum_congr rfl off
      rw [← Finset.add_sum_erase _ (fun q => Function.update n k (n k - 1) q) (mem_univ k),
        ← Finset.add_sum_erase _ (fun q => n q) (mem_univ k), off', Function.update_self]
      omega
    have prod : ∏ q, (n q).factorial =
        n k * ∏ q, (Function.update n k (n k - 1) q).factorial := by
      rw [← Finset.mul_prod_erase _ (fun q => (n q).factorial) (mem_univ k),
        ← Finset.mul_prod_erase _ (fun q => (Function.update n k (n k - 1) q).factorial)
          (mem_univ k), Function.update_self,
        Finset.prod_congr rfl fun q hq => congrArg Nat.factorial (off q hq), ← mul_assoc,
        Nat.mul_factorial_pred h]
    rw [prod, mul_assoc, Nat.multinomial_spec, sum]
  have pos : 0 < ∑ q, n q := by
    refine Nat.pos_of_ne_zero fun h => hn (funext fun q => ?_)
    exact (Finset.sum_eq_zero_iff.mp h) q (mem_univ q)
  have total : (∏ q, (n q).factorial) * Nat.multinomial univ n = (∏ q, (n q).factorial) *
      ∑ k, if n k = 0 then 0 else Nat.multinomial univ (Function.update n k (n k - 1)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => key k, ← Finset.sum_mul,
      Nat.mul_factorial_pred pos.ne']
    exact Nat.multinomial_spec univ n
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun q _ => Nat.factorial_pos (n q)) total

end Multinomial

theorem sum_update {m : ℕ} (e : Fin m → S →₀ ℕ) (n : Fin m → ℕ) (k : Fin m) (c : ℕ) :
    ∑ j, Function.update n k (c + 1) j • e j =
      ∑ j, Function.update n k c j • e j + e k := by
  have off : ∀ c', ∑ j ∈ univ.erase k, Function.update n k c' j • e j =
      ∑ j ∈ univ.erase k, n j • e j := fun c' => Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ (fun j => Function.update n k (c + 1) j • e j) (mem_univ k),
    ← Finset.add_sum_erase _ (fun j => Function.update n k c j • e j) (mem_univ k), off, off]
  simp only [Function.update_self, add_smul, one_smul]
  abel

/-- When the combinations `∑ n_k e_k` are distinct, the coefficient of `1/(1 - ∑_k X^{e_k})` at
`∑ n_k e_k` is the multinomial coefficient of `n`. -/
theorem geo_multinomial (hs : PrimeSet S) {m : ℕ} {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0)
    (inj : Function.Injective fun n : Fin m → ℕ => ∑ k, n k • e k) (n : Fin m → ℕ) :
    MvPowerSeries.coeff (∑ k, n k • e k) (geo e) = (Nat.multinomial univ n : K) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k, n k := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing n with
  | _ N ih =>
  rw [geo_coeff he]
  by_cases hn : n = 0
  · subst hn
    have z : ∑ k, (0 : Fin m → ℕ) k • e k = 0 := by simp
    rw [z, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    · simp [Nat.multinomial]
    · intro k _
      exact ite_eq_right fun h => he k (le_antisymm h (Finsupp.le_def.mpr fun _ => Nat.zero_le _))
  have ne : ∑ k, n k • e k ≠ 0 := fun h => hn (inj (h.trans (by simp)))
  rw [ite_eq_right ne, zero_add, multinomial_rec n hn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : n k = 0
  · rw [ite_eq_left hk, Nat.cast_zero]
    by_cases le : e k ≤ ∑ j, n j • e j
    · rw [ite_eq_left le]
      by_contra nz
      obtain ⟨n', h'⟩ := (geo_support hs he _).mp nz
      have h1 : ∑ j, n j • e j = ∑ j, Function.update n' k (n' k + 1) j • e j := by
        rw [sum_update, Function.update_eq_self, ← h', tsub_add_cancel_of_le le]
      have h2 := congrFun (inj h1) k
      rw [Function.update_self, hk] at h2
      omega
    · exact ite_eq_right le
  · rw [ite_eq_right hk]
    have h1 : ∑ j, n j • e j = ∑ j, Function.update n k (n k - 1) j • e j + e k := by
      rw [← sum_update, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), Function.update_eq_self]
    rw [h1, ite_eq_left le_add_self, add_tsub_cancel_right]
    have off : ∑ j ∈ univ.erase k, Function.update n k (n k - 1) j = ∑ j ∈ univ.erase k, n j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    have less : ∑ j, Function.update n k (n k - 1) j < N := by
      rw [hN, ← Finset.add_sum_erase _ (fun j => Function.update n k (n k - 1) j) (mem_univ k),
        ← Finset.add_sum_erase _ (fun j => n j) (mem_univ k), off, Function.update_self]
      omega
    exact ih _ less (Function.update n k (n k - 1)) rfl

/-! ### The products of all but one of the primes -/

/-- The exponent vector of `∏_{q ≠ p} q`. -/
def others (p : S) : S →₀ ℕ := ∑ q ∈ univ.erase p, Finsupp.single q 1

theorem others_apply (p q : S) : others p q = if q = p then 0 else 1 := by
  unfold others
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases h : q = p
  · rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun e => ?_
    exact Finset.ne_of_mem_erase hx (e.trans h)
  · rw [ite_eq_right h, Finset.sum_eq_single q (fun x _ hx => ite_eq_right hx)
      (fun hq => absurd (Finset.mem_erase.mpr ⟨h, mem_univ q⟩) hq), ite_eq_left rfl]

theorem index_others (p : S) : index S (others p) = ∏ q ∈ univ.erase p, (q : ℕ) := by
  unfold index
  rw [← Finset.mul_prod_erase _ _ (mem_univ p), others_apply, ite_eq_left rfl, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [others_apply, ite_eq_right (Finset.ne_of_mem_erase hq), pow_one]

theorem others_ne (h : 2 ≤ Fintype.card S) (p : S) : others p ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q : S, q ≠ p := by
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp h
    exact exists_ne p
  intro e
  have := others_apply p q
  rw [e, ite_eq_right hq] at this
  exact absurd this (by simp)

/-- The entries of `∑_p n_p e_p`: at `q` the sum of the `n_p` with `p ≠ q`. -/
theorem combination_apply {m : ℕ} (φ : Fin m ≃ S) (n : Fin m → ℕ) (k : Fin m) :
    (∑ j, n j • others (φ j)) (φ k) + n k = ∑ j, n j := by
  rw [Finsupp.finsetSum_apply, ← Finset.sum_erase_add _ n (mem_univ k)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (mem_univ k)]
  simp only [Finsupp.smul_apply, others_apply, smul_eq_mul, ↓reduceIte, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right fun e => Finset.ne_of_mem_erase hj (φ.injective e).symm, mul_one]

/-- The products of powers of the bases have a unique representation. -/
theorem combination_injective {m : ℕ} (hm : 2 ≤ m) (φ : Fin m ≃ S) :
    Function.Injective fun n : Fin m → ℕ => ∑ j, n j • others (φ j) := by
  intro n n' h
  have total : ∀ n : Fin m → ℕ,
      ∑ k, (∑ j, n j • others (φ j)) (φ k) + ∑ j, n j = m * ∑ j, n j := by
    intro n
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => combination_apply φ n k]
    simp
  have e1 := total n
  have e2 := total n'
  have h' : ∑ j, n j • others (φ j) = ∑ j, n' j • others (φ j) := h
  rw [h'] at e1
  have same : ∑ j, n j = ∑ j, n' j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h3 : (1 + m) * ∑ j, n j = (1 + m) * ∑ j, n' j := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3
  funext k
  have c1 := combination_apply φ n k
  have c2 := combination_apply φ n' k
  rw [h'] at c1
  omega

section Facts
variable (hs : PrimeSet S) {m : ℕ} (hm : 3 ≤ m) (φ : Fin m ≃ S)
include hs hm

omit hs in
theorem facts_ne (k : Fin m) : others (φ k) ≠ 0 :=
  others_ne (by rw [← Fintype.card_congr φ, Fintype.card_fin]; omega) _

/-- The trace at `p` is the point of the base prime to `p`. -/
theorem facts_trace (k : Fin m) :
    trace (single (geo fun j => others (φ j))) (φ k) = {Fam.xvec S (index S (others (φ k)))} := by
  rw [geo_trace hs (some Cons.labelOne) (facts_ne hm φ) (φ k)]
  have : {j : Fin m | ¬ ((φ k : S) : ℕ) ∣ index S (others (φ j))} = {k} := by
    ext j
    rw [Set.mem_ofPred_eq, dvd_index hs, not_not, others_apply, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hj
      rw [ite_eq_right fun e => hj (φ.injective e).symm] at h
      exact absurd h one_ne_zero
    · rintro rfl
      exact ite_eq_left rfl
  rw [this, Set.image_singleton, convexHull_singleton]

theorem facts_mem (k : Fin m) :
    Fam.xvec S (index S (others (φ k))) ∈ limitingSupport (single (geo fun j => others (φ j))) ∧
      Fam.xvec S (index S (others (φ k))) (φ k) = 0 := by
  have h : Fam.xvec S (index S (others (φ k))) ∈
      trace (single (geo fun j => others (φ j))) (φ k) := by
    rw [facts_trace hs hm φ k]
    exact Set.mem_singleton _
  exact ⟨h.1, h.2 (φ k).2⟩

theorem facts_distinct {k l : Fin m} (h : k ≠ l) :
    Fam.xvec S (index S (others (φ k))) ≠ Fam.xvec S (index S (others (φ l))) := by
  intro e
  have h1 := (facts_mem hs hm φ k).2
  rw [e, xvec_eq_zero hs (Cons.two_le_index hs (facts_ne hm φ l)), dvd_index hs, not_not,
    others_apply, ite_eq_right fun e => h (φ.injective e)] at h1
  exact absurd h1 one_ne_zero

theorem facts_spread : Spread (single (geo fun j => others (φ j))) := by
  intro u w hu hw
  have d := fun {k l : Fin m} (h : k ≠ l) => facts_distinct hs hm φ h
  refine not_segment hu hw (fun k => Fam.xvec S (index S (others (φ k)))) (fun k => φ k)
    (fun k => (facts_mem hs hm φ k).1) (fun k => (facts_mem hs hm φ k).2) (fun k y hy h0 => ?_)
    (k₀ := ⟨0, by omega⟩) (k₁ := ⟨1, by omega⟩) (k₂ := ⟨2, by omega⟩)
    (d (by simp)) (d (by simp)) (d (by simp))
  have h : y ∈ trace (single (geo fun j => others (φ j))) (φ k) := ⟨hy, fun _ => h0⟩
  rw [facts_trace hs hm φ k] at h
  exact h

/-- Theorem 2.8 does not apply, for any `p ≠ q`, constants and bases. -/
theorem facts_face {p q : S} (pq : p ≠ q) {c Γ : ℝ} (hc : 0 < c) {ι : Type} [Fintype ι]
    (b : ι → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ listSupport (single (geo fun j => others (φ j))),
      (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log (p : ℕ) ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  obtain ⟨r, hr⟩ : ∃ r : S, r ∉ ({p, q} : Finset S) := by
    by_contra! h
    have h1 : (univ : Finset S).card ≤ ({p, q} : Finset S).card :=
      Finset.card_le_card fun x _ => h x
    have h2 := Finset.card_le_two (a := p) (b := q)
    rw [Finset.card_univ, ← Fintype.card_congr φ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  refine face_fails hs pq (Ne.symm hr.1) (Ne.symm hr.2) (N := m - 1) (by omega) (fun j => ?_) hc b hb
  let k := φ.symm p
  let n : Fin m → ℕ := Function.update (fun _ => j) k (j ^ 2)
  have pk : φ k = p := φ.apply_symm_apply p
  have sum : ∑ i, n i = j ^ 2 + (m - 1) * j := by
    have nk : n k = j ^ 2 := Function.update_self _ _ _
    have off : ∀ i ∈ univ.erase k, n i = j := fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [← Finset.add_sum_erase _ (fun i => n i) (mem_univ k), Finset.sum_congr rfl off, nk]
    simp [Finset.card_erase_of_mem]
  have hx : ∀ x : S, x ≠ p → j ^ 2 ≤ (∑ i, n i • others (φ i)) x := by
    intro x hx
    have h := combination_apply φ n (φ.symm x)
    have hn : n (φ.symm x) = j :=
      Function.update_of_ne (fun e => hx (φ.symm.injective e)) _ _
    rw [φ.apply_symm_apply, hn, sum] at h
    have : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨∑ i, n i • others (φ i), ?_, ?_, hx q pq.symm, hx r hr.1⟩
  · rw [listSupport_single]
    exact ⟨_, (geo_support hs (facts_ne hm φ) _).mpr ⟨n, rfl⟩, rfl⟩
  · have h := combination_apply φ n k
    rw [pk, sum, show n k = j ^ 2 from Function.update_self _ _ _] at h
    omega

end Facts

/-! ### The bases 6, 10, 15 -/

/-- `6`, `10`, `15` are prime to `5`, `3`, `2`. -/
def primeTo : Fin 3 ≃ three := Equiv.ofBijective ![p5, p3, p2] (by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  · intro p
    rcases three_cases p with rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩)

theorem baseExponents_eq : baseExponents = fun k => others (primeTo k) := by
  funext k
  refine Finsupp.ext fun q => ?_
  rw [others_apply]
  have h0 : baseExponents 0 q = if q = p5 then 0 else 1 := by
    rcases three_cases q with rfl | rfl | rfl <;> simp [baseExponents]
  have h1 : baseExponents 1 q = if q = p3 then 0 else 1 := by
    rcases three_cases q with rfl | rfl | rfl <;> simp [baseExponents]
  have h2 : baseExponents 2 q = if q = p2 then 0 else 1 := by
    rcases three_cases q with rfl | rfl | rfl <;> simp [baseExponents]
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

/-- **The paragraph "Three bases", first two bullets**, for `F = z/(1 - z) + F(z^6) + F(z^10) +
F(z^15)`, `F(0) = 0`, with the symbol `1/Δ`, `Δ = 1 - X_2X_3 - X_2X_5 - X_3X_5`:
* the determinant of the exponents is `-2`, the product `6^i 10^j 15^l` determines `(i, j, l)`, and its
  coefficient in `1/Δ` is `(i + j + l)!/(i! j! l!)`;
* Corollary 8.3 does not apply: every common denominator `Q` with `Q(0) = 1` (print: `Δ`) has a
  support spanning at least three dimensions;
* Theorem A(1) does not apply: in every equation `P(V) F = R`, `P ≠ 0`, `R` allowed, over any prime
  alphabet, the exponent differences of `P` span at least three dimensions;
* there is no common prime, and Theorem 2.8 does not apply for any choice of `p`, `q`, of the
  constants and of the bases.
Uses: none. -/
theorem three_bases_criteria :
    let B := geo baseExponents
    let A := single B
    (!![1, 1, 0; 1, 0, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -2 ∧
    (∀ i j l i' j' l' : ℕ, 6 ^ i * 10 ^ j * 15 ^ l = 6 ^ i' * 10 ^ j' * 15 ^ l' →
      i = i' ∧ j = j' ∧ l = l') ∧
    (∀ i j l : ℕ, ∃ a : three →₀ ℕ, index three a = 6 ^ i * 10 ^ j * 15 ^ l ∧
      MvPowerSeries.coeff a B =
        ((i + j + l).factorial / (i.factorial * j.factorial * l.factorial) : ℕ)) ∧
    (∀ Q : MvPolynomial three K, constantCoeff Q = 1 →
      (∃ N : MvPolynomial three K, (Q : RowRing three) * B = N) →
      3 ≤ Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (three →₀ ℕ))))) ∧
    (∀ F : Series, PowerSeries.constantCoeff F = 0 →
      F = basisSeed (some Cons.labelOne) + (V 6 F + V 10 F + V 15 F) →
      ∀ T : Alphabet, PrimeSet T → ∀ P : MvPolynomial T K, P ≠ 0 → AllowedRHS (applyOp T P F) →
        3 ≤ Module.finrank ℚ (Width.diffSpace fun _ : Unit => P)) ∧
    (∀ p ∈ three, ∀ c Γ : ℝ, 0 < c →
      ¬ ∀ s ∈ listSupport A, c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p) ∧
    ∀ p ∈ three, ∀ q ∈ three, p ≠ q → ∀ c Γ : ℝ, 0 < c → ∀ (ι : Type) [Fintype ι] (b : ι → ℕ),
      (∀ i, 1 < b i) → ¬ ∀ s ∈ listSupport A,
        (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
        ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  intro B A
  have hs := three_prime
  have inj : Function.Injective fun n : Fin 3 → ℕ => ∑ k, n k • baseExponents k := by
    rw [baseExponents_eq]
    exact combination_injective (by norm_num) primeTo
  have prod : ∀ i j l : ℕ, index three (∑ k, (![i, j, l] : Fin 3 → ℕ) k • baseExponents k) =
      6 ^ i * 10 ^ j * 15 ^ l := by
    intro i j l
    rw [Cons.index_sum_smul, Fin.prod_univ_three, base_index, base_index, base_index]
    rfl
  have sp : Spread A := by
    have h := facts_spread hs (le_refl 3) primeTo
    rwa [← baseExponents_eq] at h
  have F0 := three_bases.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp
  · intro i j l i' j' l' h
    rw [← prod, ← prod] at h
    have e := inj (indexInj hs h)
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
  · intro i j l
    refine ⟨_, prod i j l, ?_⟩
    rw [geo_multinomial hs base_ne inj, Nat.multinomial_univ_three]
  · intro Q one ⟨N, hN⟩
    exact denominator_dim hs A sp Q one fun _ _ => ⟨N, hN⟩
  · intro F h0 hF T hT P hP hr
    exact equation_dim A (column_regular _ fun _ => geo_regular base_ne) hs sp (F0 F h0 hF) h0 hT P
      hP hr
  · intro p hp c Γ hc
    refine common_fails A hp ?_ hc
    have h := facts_mem hs (le_refl 3) primeTo (primeTo.symm ⟨p, hp⟩)
    have t := facts_trace hs (le_refl 3) primeTo (primeTo.symm ⟨p, hp⟩)
    rw [← baseExponents_eq, primeTo.apply_symm_apply] at t
    exact ⟨_, t.symm ▸ Set.mem_singleton _⟩
  · intro p hp q hq ne c Γ hc ι _ b hb
    have h := facts_face hs (le_refl 3) primeTo (p := ⟨p, hp⟩) (q := ⟨q, hq⟩)
      (fun e => ne (congrArg Subtype.val e)) hc (Γ := Γ) b hb
    rwa [← baseExponents_eq] at h

/-! ### `m ≥ 3` primes -/

/-- **The last sentences of the paragraph "Three bases".** `S` is a set of `m ≥ 3` primes and
`b_p = ∏_{q ≠ p} q`. For `F(0) = 0`, `F(z) = z/(1 - z) + ∑_p F(z^{b_p})`, the symbol is
`(1 - ∑_p ∏_{q ≠ p} X_q)⁻¹` at `z/(1 - z)`. The matrix of the exponents has determinant
`(-1)^{m-1}(m - 1)`; the support is the set of the products `∏_p b_p^{n_p}`, which determine `n`, with
multinomial coefficients; `Λ` is the hull of the points `x(b_p)`; the trace at `p` is `{x(b_p)}`. None
of Corollary 8.3, Theorem A(1), the common-prime paragraph, Theorem 2.8 and Theorem 6.3 applies.
Uses: none. -/
theorem products_but_one (hs : PrimeSet S) (hm : 3 ≤ S.card) :
    let base : S → ℕ := fun p => ∏ q ∈ univ.erase p, (q : ℕ)
    ∃ B : RowRing S,
    B * (1 - ∑ p, MvPowerSeries.monomial (others p) (1 : K)) = 1 ∧
    (∀ p, index S (others p) = base p) ∧
    (∀ F : Series, PowerSeries.constantCoeff F = 0 →
      F = basisSeed (some Cons.labelOne) + ∑ p, V (base p) F → F = action hs (single B ())) ∧
    ((Matrix.of fun p q : S => others p q).map (Nat.cast : ℕ → ℤ)).det =
      (-1 : ℤ) ^ (S.card - 1) * ((S.card : ℤ) - 1) ∧
    listSupport (single B) = {s | ∃ n : S → ℕ, s = ∏ p, base p ^ n p} ∧
    (∀ n n' : S → ℕ, ∏ p, base p ^ n p = ∏ p, base p ^ n' p → n = n') ∧
    (∀ n : S → ℕ, MvPowerSeries.coeff (∑ p, n p • others p) B = (Nat.multinomial univ n : K)) ∧
    limitingSupport (single B) = convexHull ℝ (Set.range fun p => Fam.xvec S (base p)) ∧
    (∀ p : S, trace (single B) p = {Fam.xvec S (base p)}) ∧
    (∀ Q : MvPolynomial S K, constantCoeff Q = 1 →
      (∃ N : MvPolynomial S K, (Q : RowRing S) * B = N) →
      3 ≤ Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ))))) ∧
    (∀ F : Series, PowerSeries.constantCoeff F = 0 → F = action hs (single B ()) →
      ∀ T : Alphabet, PrimeSet T → ∀ P : MvPolynomial T K, P ≠ 0 → AllowedRHS (applyOp T P F) →
        3 ≤ Module.finrank ℚ (Width.diffSpace fun _ : Unit => P)) ∧
    (∀ p ∈ S, ∀ c Γ : ℝ, 0 < c →
      ¬ ∀ s ∈ listSupport (single B),
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ c Γ : ℝ, 0 < c → ∀ (ι : Type) [Fintype ι] (b : ι → ℕ),
      (∀ i, 1 < b i) → ¬ ∀ s ∈ listSupport (single B),
        (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
        ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) ∧
    ∀ (ι : Type) [Fintype ι] (b : ι → S → ℝ), (∀ i p, 0 ≤ b i p) → (∀ i, ∑ p, b i p ≤ 1) →
      (∀ x ∈ limitingSupport (single B), ∃ i, ∀ p, b i p ≤ x p) → ¬ ∑ i, (1 - ∑ p, b i p) < 1 := by
  intro base
  have hbase : ∀ p, index S (others p) = base p := index_others
  let φ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin S.card → S →₀ ℕ := fun k => others (φ k)
  have he : ∀ k, e k ≠ 0 := facts_ne hm φ
  have inj : Function.Injective fun n : Fin S.card → ℕ => ∑ k, n k • e k :=
    combination_injective (by omega) φ
  have reindex : ∀ n : S → ℕ, ∑ k, (n ∘ φ) k • e k = ∑ p, n p • others p := fun n =>
    φ.sum_comp fun p => n p • others p
  have sp : Spread (single (geo e)) := facts_spread hs hm φ
  have lim : limitingSupport (single (geo e)) =
      convexHull ℝ (Set.range fun p => Fam.xvec S (base p)) := by
    refine (geo_limiting hs (some Cons.labelOne) he).trans (congrArg _ ?_)
    rw [← φ.surjective.range_comp]
    exact congrArg Set.range (funext fun k => congrArg _ (hbase (φ k)))
  have tr : ∀ p : S, trace (single (geo e)) p = {Fam.xvec S (base p)} := by
    intro p
    have h := facts_trace hs hm φ (φ.symm p)
    rw [φ.apply_symm_apply, hbase] at h
    exact h
  refine ⟨geo e, ?_, hbase, ?_, ?_, ?_, ?_, ?_, lim, tr, ?_, ?_, ?_, ?_, ?_⟩
  · have h := geo_mul he
    rwa [φ.sum_comp fun p => MvPowerSeries.monomial (others p) (1 : K)] at h
  · intro F h0 hF
    refine action_geo hs (some Cons.labelOne) he h0 ?_
    rw [φ.sum_comp fun p => V (index S (others p)) F]
    simp only [hbase]
    exact hF
  · have h : (Matrix.of fun p q : S => others p q).map (Nat.cast : ℕ → ℤ) =
        -(1 + Matrix.replicateCol Unit (fun _ : S => (-1 : ℤ)) *
          Matrix.replicateRow Unit fun _ : S => (1 : ℤ)) := by
      ext p q
      simp only [Matrix.map_apply, Matrix.of_apply, others_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
      by_cases hpq : q = p
      · simp [hpq]
      · simp [hpq, Ne.symm hpq]
    rw [h, Matrix.det_neg, Matrix.det_one_add_replicateCol_mul_replicateRow]
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le hm
    have hc : Fintype.card S = S.card := Fintype.card_coe S
    simp only [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, hc, nsmul_eq_mul]
    rw [show S.card = (S.card - 1) + 1 by omega]
    push_cast
    rw [pow_succ]
    ring
  · refine (geo_list hs (some Cons.labelOne) he).trans ?_
    ext s
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n ∘ φ.symm, ?_⟩
      rw [← φ.prod_comp fun p => base p ^ (n ∘ φ.symm) p]
      exact Finset.prod_congr rfl fun k _ => by
        rw [Function.comp_apply, φ.symm_apply_apply, ← hbase]
    · rintro ⟨n, rfl⟩
      refine ⟨n ∘ φ, ?_⟩
      rw [← φ.prod_comp fun p => base p ^ n p]
      exact Finset.prod_congr rfl fun k _ => by rw [Function.comp_apply, ← hbase]
  · intro n n' h
    have ix : ∀ n : S → ℕ, index S (∑ p, n p • others p) = ∏ p, base p ^ n p := fun n => by
      rw [Cons.index_sum_smul]
      exact Finset.prod_congr rfl fun p _ => by rw [hbase]
    rw [← ix, ← ix] at h
    have h1 := indexInj hs h
    rw [← reindex, ← reindex] at h1
    have h2 := inj h1
    funext p
    have h3 := congrFun h2 (φ.symm p)
    simpa using h3
  · intro n
    rw [← reindex, geo_multinomial hs he inj]
    have : Nat.multinomial univ (n ∘ φ) = Nat.multinomial univ n := by
      unfold Nat.multinomial
      rw [show ∑ k, (n ∘ φ) k = ∑ p, n p from φ.sum_comp n,
        show ∏ k, ((n ∘ φ) k).factorial = ∏ p, (n p).factorial from
          φ.prod_comp fun p => (n p).factorial]
    rw [this]
  · intro Q one ⟨N, hN⟩
    exact denominator_dim hs _ sp Q one fun _ _ => ⟨N, hN⟩
  · intro F h0 hF T hT P hP hr
    exact equation_dim _ (column_regular _ fun _ => geo_regular he) hs sp hF h0 hT P hP hr
  · intro p hp c Γ hc
    refine common_fails _ hp ?_ hc
    rw [tr ⟨p, hp⟩]
    exact Set.singleton_nonempty _
  · intro p hp q hq ne c Γ hc ι _ b hb
    exact facts_face hs hm φ (p := ⟨p, hp⟩) (q := ⟨q, hq⟩)
      (fun h => ne (congrArg Subtype.val h)) hc b hb
  · intro ι _ b pos le cover strict
    have conn : IsPreconnected (limitingSupport (single (geo e))) := by
      rw [lim]
      exact (convex_convexHull ℝ _).isPreconnected
    have sum : ∀ x ∈ limitingSupport (single (geo e)), ∑ p, x p = 1 := fun x hx => by
      rw [limitingSupport_eq] at hx
      exact (Fam.limSupport_sub S hs (listSupport_smooth hs _) hx).2
    refine absurd (no_cover conn ⟨_, (facts_mem hs hm φ ⟨0, by omega⟩).1⟩ sum (fun p => ?_) b pos le
      cover) (not_le.mpr strict)
    have h := facts_mem hs hm φ (φ.symm p)
    rw [φ.apply_symm_apply] at h
    exact ⟨_, h⟩

end
end CandidateI.Trace.ThreeBases
