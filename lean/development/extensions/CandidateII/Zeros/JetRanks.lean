import CandidateII.Zeros.Smith
import CandidateII.Zeros.Criterion
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The rank at successive derivative orders: formula (6.1) (Article II, label `profiles:smithformula`)

`x` is a point, `S` a finite set of labels prime to `q`, and `R_J` the transcendence degree over `K` of the numbers
`(θ^j F)(x^n)`, `n ∈ S`, `0 ≤ j ≤ J`. `valueMatrix a x h S` is the transport matrix `T_h` of values at the point
`x exp u`, restricted to the rows in `S` and the terminal labels reached from `S`; its entries are in `K[[u]]`.

* `coeff_expand`: the coefficient of `u^r` in `P((x exp u)^n)` is `n^r / r! · (θ^r P)(x^n)`.
* `jetMatrix_eq`: up to nonzero factors for each row and each column, the linear part of the transport of the jets is the
  matrix of `M(u)` modulo `u^{J+1}`.
* `formula_6_1`: `R_J = ∑ i, max(0, J+1-e_i)` and `R_J = R_{J-1} + #{i : e_i ≤ J}`, when the terminal jets at the depth `h`
  are independent and `u^{e_1}, …, u^{e_r}` are the nonzero invariant factors of `M(u)`.
* `exponents_depth`: the exponents do not depend on `h`.
* `exists_formula_6_1`: under deep independence such `h` and `e_i` exist at every point.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II229 Finset Filter
open II230 (off)
open scoped Classical Matrix

section Expand
variable {K : Type} [Field K] [CharZero K]

/-- The point `x exp u`. -/
def expPoint (x : K) : PowerSeries K := PowerSeries.C x * PowerSeries.exp K

omit [CharZero K] in
theorem euler_iterate_add (r : ℕ) (P Q : Polynomial K) : euler^[r] (P + Q) = euler^[r] P + euler^[r] Q := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      euler, euler, euler, Polynomial.derivative_add, mul_add]

theorem euler_iterate_monomial (r d : ℕ) (c : K) :
    euler^[r] (Polynomial.monomial d c) = Polynomial.monomial d (c * (d : K) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, euler, Polynomial.derivative_monomial]
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.add_sub_cancel, Polynomial.X_mul_monomial, pow_succ, mul_assoc]

/-- The coefficient of `u^r` in `P((x exp u)^n)` is `n^r / r! · (θ^r P)(x^n)`. -/
theorem coeff_expand (x : K) (n r : ℕ) (P : Polynomial K) :
    PowerSeries.coeff r (Polynomial.aeval (expPoint x ^ n) P) =
      (n : K) ^ r / (r.factorial : K) * (euler^[r] P).eval (x ^ n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, euler_iterate_add, Polynomial.eval_add, mul_add]
  | monomial d c =>
    rw [euler_iterate_monomial, Polynomial.eval_monomial, Polynomial.aeval_monomial, expPoint, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← map_pow, ← mul_assoc, PowerSeries.exp_pow_eq_rescale_exp]
    have h : algebraMap K (PowerSeries K) c * PowerSeries.C (x ^ (n * d)) = PowerSeries.C (c * x ^ (n * d)) := by
      rw [map_mul]
      rfl
    rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
      map_natCast, Nat.cast_mul, mul_pow, pow_mul]
    ring

end Expand

section Matrix
variable {K : Type} [Field K] [CharZero K] {q m M : ℕ} (a : Alphabet K q m M)

/-- The terminal labels reached from `S` at depth `h`: the products `n b`, `n ∈ S`, `b` an index of `P_b`. -/
def reached (h : ℕ) (S : Finset (Lab q)) : Finset (Lab q) :=
  S.biUnion (fun n => (merged a h).support.attach.image (fun b =>
    ⟨n.val * b.val, Nat.mul_pos n.property.1 (II229.valid a h b.val b.property).1,
      n.property.2.mul_left (II229.valid a h b.val b.property).2.1⟩))

omit [CharZero K] in
theorem mem_reached {h : ℕ} {S : Finset (Lab q)} {n : Lab q} (hn : n ∈ S) {b : ℕ}
    (hb : b ∈ (merged a h).support) {k : Lab q} (hk : k.val = n.val * b) : k ∈ reached a h S :=
  mem_biUnion.mpr ⟨n, hn, mem_image.mpr ⟨⟨b, hb⟩, mem_attach _ _, Subtype.ext hk.symm⟩⟩

/-- `M(u)`: the transport matrix `T_h` of values at the point `x exp u`, with rows in `S` and the columns reached
from `S`. The entry of the row `n` and the column `k` is `P_{k/n}((x exp u)^n)`. -/
def valueMatrix (x : K) (h : ℕ) (S : Finset (Lab q)) : Matrix S (reached a h S) (PowerSeries K) := fun n k =>
  if n.val.val ∣ k.val.val then Polynomial.aeval (expPoint x ^ n.val.val) (merged a h (k.val.val / n.val.val))
  else 0

/-- Factor of the row `(n,j)`: `j! / n^j`. -/
def rowFactor (S : Finset (Lab q)) (N : ℕ) (p : S × Fin N) : K :=
  (p.2.val.factorial : K) / (p.1.val.val : K) ^ p.2.val

/-- Factor of the column `(k,i)`: `(q^h k)^i / i!`. -/
def colFactor (h : ℕ) (T : Finset (Lab q)) (N : ℕ) (p : T × Fin N) : K :=
  ((q ^ h * p.1.val.val : ℕ) : K) ^ p.2.val / (p.2.val.factorial : K)

theorem rowFactor_ne_zero (S : Finset (Lab q)) (N : ℕ) (p : S × Fin N) : rowFactor (K := K) S N p ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.1.val.property.1.ne'))

theorem colFactor_ne_zero (hq : 0 < q) (h : ℕ) (T : Finset (Lab q)) (N : ℕ) (p : T × Fin N) :
    colFactor (K := K) h T N p ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos hq h) p.1.val.property.1).ne'))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The linear part of the transport of the jets `(θ^j F)(x^n)`, `n ∈ S`, `j < N`. -/
def jetMatrix (x : K) (h : ℕ) (S : Finset (Lab q)) (N : ℕ) :
    Matrix (S × Fin N) (reached a h S × Fin N) K := fun p z => jetRow a x h (p.1.val, p.2.val) (z.1.val, z.2.val)

/-- **The linear part of the transport of the jets is `M(u)` modulo `u^N`**, up to an invertible rescaling of rows and
columns. -/
theorem jetMatrix_eq (x : K) (h : ℕ) (S : Finset (Lab q)) (N : ℕ) :
    jetMatrix a x h S N = Matrix.diagonal (rowFactor (K := K) S N) *
      (truncMatrix (valueMatrix a x h S) N * Matrix.diagonal (colFactor (K := K) h (reached a h S) N)) := by
  ext ⟨n, j⟩ ⟨k, i⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, jetMatrix, jetRow_apply, truncMatrix]
  simp only
  by_cases hij : i.val ≤ j.val
  swap
  · rw [ite_eq_right (fun hh => hij hh.2), ite_eq_right hij, zero_mul, mul_zero]
  rw [ite_eq_left hij, valueMatrix]
  by_cases hd : n.val.val ∣ k.val.val
  swap
  · rw [ite_eq_right (fun hh => hd hh.1), ite_eq_right hd, map_zero, zero_mul, mul_zero]
  rw [ite_eq_left ⟨hd, hij⟩, ite_eq_left hd, coeff_expand, II222.coeff, rowFactor, colFactor]
  obtain ⟨d, hkd⟩ := hd
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
  simp only
  rw [hkd, Nat.mul_div_cancel_left d n.val.property.1, ht, Nat.add_sub_cancel_left,
    Nat.cast_add_choose]
  have n0 : (n.val.val : K) ≠ 0 := Nat.cast_ne_zero.mpr n.val.property.1.ne'
  have f1 : (i.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f2 : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

theorem rank_jetMatrix (x : K) (h : ℕ) (S : Finset (Lab q)) (N : ℕ) :
    (jetMatrix a x h S N).rank = (truncMatrix (valueMatrix a x h S) N).rank := by
  have u1 : IsUnit (Matrix.diagonal (rowFactor (K := K) S N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => rowFactor_ne_zero S N p)).isUnit
  have u2 : IsUnit (Matrix.diagonal (colFactor (K := K) h (reached a h S) N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => colFactor_ne_zero a.pq h _ N p)).isUnit
  rw [jetMatrix_eq, Matrix.rank_mul_eq_right_of_isUnit_det _ _ u1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ u2]

end Matrix

section Formula
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q m M : ℕ}

/-- `R_J`, with `N = J + 1`: the transcendence degree over `K` of the numbers `(θ^j F)(x^n)`, `n ∈ S`, `j < N`. -/
def jetDegree (f : PowerSeries K) (x : K) (S : Finset (Lab q)) (N : ℕ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K
    (Set.range (fun p : S × Fin N => jets f (x ^ p.1.val.val) p.2.val)))

variable (e : Equation K q m M) {x : K}

/-- Affine elimination for the completed list, at a depth with independent terminal jets. -/
theorem jet_elimination (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    (S : Finset (Lab q)) (N : ℕ) : jetDegree e.f x S N = ((jetMatrix e.a x h S N).rank : Cardinal) ∧
    RingHom.ker (MvPolynomial.aeval (R := K) (fun p : S × Fin N => jets e.f (x ^ p.1.val.val) p.2.val)) =
      Ideal.span {p | ∃ c : S × Fin N → K, (jetMatrix e.a x h S N)ᵀ *ᵥ c = 0 ∧ p = ∑ i, MvPolynomial.C (c i) *
        (MvPolynomial.X i - MvPolynomial.C (off e.a e.P (x ^ i.1.val.val) h i.2.val))} := by
  let g : reached e.a h S × Fin N → Obs q := fun z => (z.1.val, z.2.val)
  have hg : Function.Injective g := by
    intro z w hzw
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hzw)) (Fin.ext (congrArg Prod.snd hzw))
  refine AffineElimination.affine_elimination (jetMatrix e.a x h S N)
    (fun p : S × Fin N => off e.a e.P (x ^ p.1.val.val) h p.2.val)
    (fun p : S × Fin N => jets e.f (x ^ p.1.val.val) p.2.val) (ai.comp g hg) ?_
  rintro ⟨n, j⟩
  refine (jet_row e hx h ai (n.val, j.val)).trans ?_
  rw [rowValue]
  congr 1
  have sub : (jetRow e.a x h (n.val, j.val)).support ⊆ univ.image g := by
    rintro ⟨k, i⟩ hz
    rw [Finsupp.mem_support_iff, jetRow_apply] at hz
    split at hz
    · next hc =>
      obtain ⟨⟨d, hd⟩, hi⟩ := hc
      simp only at hd hi hz
      have hs : d ∈ (merged e.a h).support := by
        rw [Finsupp.mem_support_iff]
        intro h0
        rw [hd, Nat.mul_div_cancel_left d n.val.property.1, h0] at hz
        apply hz
        have ez (r : ℕ) : euler^[r] (0 : Polynomial K) = 0 := by
          have := euler_iterate_monomial (K := K) r 0 0
          simpa using this
        simp [II222.coeff, ez]
      exact mem_image.mpr ⟨(⟨k, mem_reached e.a n.property hs hd⟩, ⟨i, lt_of_le_of_lt hi j.isLt⟩), mem_univ _, rfl⟩
    · exact absurd rfl hz
  rw [Finsupp.sum_of_support_subset _ sub _ (fun _ _ => by rw [map_zero, zero_mul]),
    sum_image (fun a _ b _ hab => hg hab)]
  rfl

/-- `R_J` is the rank of the linear part of the transport to a depth with independent terminal jets. -/
theorem jetDegree_eq_rank (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    (S : Finset (Lab q)) (N : ℕ) : jetDegree e.f x S N = ((jetMatrix e.a x h S N).rank : Cardinal) :=
  (jet_elimination e hx h ai S N).1

/-- **Formula (6.1).** Let the terminal jets at the depth `h` be independent, and let `u^{e_1}, …, u^{e_r}` be the nonzero
invariant factors of `M(u)`, the transport matrix `T_h` of values at `x exp u`. Then `R_J = ∑ i, max(0, J+1-e_i)` for every
`J ≥ 0`, and `R_J - R_{J-1} = #{i : e_i ≤ J}`, `R_{-1} = 0`.

Difference: `R_J` is `jetDegree` with `J + 1` orders, a cardinal; the second formula is written as a sum. The article says
"up to units"; `SmithBases` takes the factors normalized to powers of `u`. -/
theorem formula_6_1 (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    (S : Finset (Lab q)) {r : ℕ} {ε : Fin r → ℕ} (smith : SmithBases (valueMatrix e.a x h S) r ε) (J : ℕ) :
    jetDegree e.f x S (J + 1) = ((∑ i, (J + 1 - ε i) : ℕ) : Cardinal) ∧
    jetDegree e.f x S (J + 1) = jetDegree e.f x S J + ((univ.filter (fun i => ε i ≤ J)).card : Cardinal) := by
  have key (N : ℕ) : jetDegree e.f x S N = ((∑ i, (N - ε i) : ℕ) : Cardinal) := by
    rw [jetDegree_eq_rank e hx h ai, rank_jetMatrix, rank_truncMatrix smith]
  refine ⟨key _, ?_⟩
  rw [key, key, sum_succ_sub]
  push_cast
  rfl

/-- **The exponents `e_i` do not depend on the depth `h`.** -/
theorem exponents_depth (hx : disk x) (h h' : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    (ai' : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h' * z.1.val)) z.2))
    (S : Finset (Lab q)) {r r' : ℕ} {ε : Fin r → ℕ} {ε' : Fin r' → ℕ}
    (smith : SmithBases (valueMatrix e.a x h S) r ε) (smith' : SmithBases (valueMatrix e.a x h' S) r' ε') :
    (univ : Finset (Fin r)).val.map ε = (univ : Finset (Fin r')).val.map ε' := by
  apply exponents_unique
  intro n
  have h1 := jetDegree_eq_rank e hx h ai S n
  rw [jetDegree_eq_rank e hx h' ai' S n, rank_jetMatrix, rank_jetMatrix, rank_truncMatrix smith,
    rank_truncMatrix smith'] at h1
  exact_mod_cast h1.symm

/-- Under deep independence for all orders, at every point there are a depth and exponents as in (6.1). -/
theorem exists_formula_6_1 (deep : DeepJets e) (hx : disk x) (S : Finset (Lab q)) :
    ∃ (h r : ℕ) (ε : Fin r → ℕ), Nonempty (SmithBases (valueMatrix e.a x h S) r ε) ∧
      ∀ J : ℕ, jetDegree e.f x S (J + 1) = ((∑ i, (J + 1 - ε i) : ℕ) : Cardinal) := by
  obtain ⟨h, ai⟩ := (deep x hx).exists
  obtain ⟨r, ε, ⟨smith⟩⟩ := exists_smithBases (valueMatrix e.a x h S)
  exact ⟨h, r, ε, ⟨smith⟩, fun J => (formula_6_1 e hx h ai S smith J).1⟩

end Formula

end CandidateII.Zeros
