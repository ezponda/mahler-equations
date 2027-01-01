import CandidateII.Local.Size

/-!
# Degree bounds with a choice of the data in each block (Article II, Lemma 3.3, `norm:size`)

`map_size` is Lemma 3.3 for one choice of the polynomials `P, Q`, of the starting sites and of the length for all the
blocks. In the article these are chosen in each block `(c, g)`. Here `β` is the finite set of the blocks and everything
depends on `b : β`.

Fixed data: the tags `T b`, the pair `d b` of polynomials `(P, Q)`, the bound `J b` for the orders and the parameter
columns `a b`. The constant `c` is chosen from them. Then come the list `u b` of the observations in the block `b`
(empty if the block does not occur), and its grid `g b`, with its own starting sites and its own length. `M'` and `N'`
bound all the site labels and all the lengths, in particular `M_max` and `N_max`.

`map_size_each_block`: the number of variables is `Σ_b d_b (J_b+1) Σ_m N_m`, and the coordinates of `(x, Φ(Y))` have a
common denominator `Q` with `Q(0) = 1`, the same for all the blocks; the degrees of `Q`, `x Q` and of all the cleared
coordinates are at most `Δ ≥ 2`, and `log Δ ≤ c (N' + log(2 + M'))`.

A row of `Φ` at a block has only inputs from this block, so its cleared coordinate is a polynomial in `x` and in the
variables of the block.

Difference: the length of a block is not free: a `Grid` has `N = 1 + ⌊log_ℓ M⌋` with `M` at least every starting site, and
the print has `N = 1 + max i` for the labels `m_0 ℓ^i`. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II119 II159 Finset
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}

/-- A sum of integers `≥ 2` is at most their product. -/
theorem sum_le_product {β : Type} (s : Finset β) (D : β → ℕ) (h : ∀ b, 2 ≤ D b) : ∑ b ∈ s, D b ≤ ∏ b ∈ s, D b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    · have h2 : 2 ≤ ∏ b ∈ s, D b := ((h c).trans (single_le_sum (fun _ _ => Nat.zero_le _) hc)).trans ih
      have := h b
      nlinarith

/-- **Lemma 3.3** (`norm:size`), with a choice of the data in each block. -/
theorem map_size_each_block (C : Type) [Field C] [Algebra (ZMod l) C] (t : Data l q I G) {β : Type} [Fintype β]
    {T : β → Tags N G} {J : β → ℕ} {d : ∀ b, Pair l j (T b) (J b)} (a : ∀ b, Model t (d b)) :
    ∃ c : ℝ, ∀ {m M : β → ℕ} {u : ∀ b, Fin (m b) → Index q G N} (g : ∀ b, Grid t j (u b) (M b) (J b))
      (gp : ∀ b, (g b).par = (a b).par), (∀ b, activeBlocks (u b) ⊆ projected (T b)) →
      ∀ M' N' : ℕ, (∀ b i, (g b).columns.site i ≤ M' ∧ (g b).columns.len i ≤ N') →
      ∑ b, (g b).columns.dim = ∑ b, ∑ z : activeBlocks (u b),
        (d b).P.natDegree * (d b).Q.natDegree * (J b + 1) * ∑ s : (g b).Sites z, II153.len s ∧
      ∃ (Δ : ℕ) (Q : Polynomial C) (r : ∀ b, LocalRows C (g b).columns.dim),
        (∀ b, Represents (g b) (a b) (gp b) (r b)) ∧
        2 ≤ Δ ∧ Real.log Δ ≤ c * ((N' : ℝ) + Real.log (2 + M')) ∧
        Q.coeff 0 = 1 ∧ Q.natDegree ≤ Δ ∧ (Polynomial.X * Q).natDegree ≤ Δ ∧
        ∀ b k, (r b).d k = Q ∧ ((r b).p k).totalDegree ≤ Δ := by
  choose c hc using fun b => map_size C t (a b)
  refine ⟨1 + ∑ b, c b, ?_⟩
  intro m M u g gp sub M' N' hb
  refine ⟨sum_congr rfl fun b _ => grid_dimension (g b) (a b) (gp b), ?_⟩
  choose D Q r rep hD hlog hQ0 hQ _ hr using fun b => (hc b (g b) (gp b) (sub b) M' N' (hb b)).2
  let R : Polynomial C := ∏ b, Q b
  let E (b : β) : Polynomial C := ∏ b' ∈ univ.erase b, Q b'
  have hE (b : β) : E b * Q b = R := prod_erase_mul _ _ (mem_univ b)
  have R0 : R.coeff 0 = 1 := by
    change Polynomial.constantCoeff (∏ b, Q b) = 1
    rw [map_prod]
    exact prod_eq_one fun b _ => hQ0 b
  have deg : R.natDegree ≤ ∑ b, D b := (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun b _ => hQ b)
  have degE (b : β) : (E b).natDegree + D b ≤ ∑ b, D b := by
    rw [← sum_erase_add univ D (mem_univ b)]
    exact Nat.add_le_add_right ((Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun b _ => hQ b)) _
  have big : ∑ b, D b ≤ ∏ b, D b := sum_le_product univ D hD
  have pos : 1 ≤ ∏ b, D b := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun b _ => by have := hD b; omega)
  refine ⟨2 * ∏ b, D b, R, fun b => ⟨fun _ => R, fun k => embed _ (E b) * (r b).p k, fun _ => R0.trans_ne one_ne_zero⟩,
    fun b k => ?_, by omega, ?_, R0, by omega, ?_, fun b k => ⟨rfl, ?_⟩⟩
  · have e := rep b k
    change Presents C _ _ R (embed _ (E b) * (r b).p k)
    rw [(hr b k).1] at e
    unfold Presents at *
    rw [map_mul, II179.factor, e, ← hE b, Polynomial.coe_mul, map_mul, mul_assoc]
  · have l2 : Real.log 2 ≤ Real.log (2 + M') := Real.log_le_log (by norm_num) (by linarith [(M'.cast_nonneg : (0:ℝ) ≤ M')])
    have n0 : (0 : ℝ) ≤ N' := N'.cast_nonneg
    have h1 : ∑ b, Real.log (D b) ≤ (∑ b, c b) * ((N' : ℝ) + Real.log (2 + M')) := by
      rw [sum_mul]
      exact sum_le_sum fun b _ => hlog b
    have D0 (b : β) : (D b : ℝ) ≠ 0 := by
      have := hD b
      exact_mod_cast (by omega : D b ≠ 0)
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (by norm_num) (prod_ne_zero_iff.mpr fun b _ => D0 b),
      Real.log_prod (fun b _ => D0 b), add_mul, one_mul]
    push_cast
    linarith
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X]
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := degEmbed (C := C) (g b).columns.dim (E b)
    have h2 := (hr b k).2
    have h3 := degE b
    omega

end CandidateII.Local
