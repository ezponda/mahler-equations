import CandidateII.Mixed.Independence
import Core.Transport

/-!
# Transport on the chain side (Theorem `mixed:weights`, (i))

"Write every resulting constant label as `q^h n` with `q ∤ n` … Transport each
row `H-h` steps, without inverting any weight." The chain equations
(mixed:chain) at a value `γ = α^{q^h n}` are one step of the stable transport
`II105.advance` (`chainStep_value`): `U_0(γ) = γ/(1-γ) + Σ_d T_0[d] U_0(γ^{qd})`
and `U_{j+1}(γ) = U_j(γ^q) + Σ_d T_{j+1}[d] U_{j+1}(γ^{qd})`. Every new label is
again prime to `q`. `chain_affine`: for every finite list of values
`W_i(α^n)`, `n ≥ 1`, and every level `H` beyond an explicit bound, the list is
`b + M ξ` with `ξ` distinct chain coordinates at level `H`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

/-! ### Splitting a label as `q^e n`, `q ∤ n` -/

/-- The exponent `e` in `N = q^e n`, `q ∤ n`. -/
def lev (q N : ℕ) : ℕ :=
  if h : q ≠ 1 ∧ N ≠ 0 then (Nat.exists_eq_pow_mul_and_not_dvd h.2 q h.1).choose else 0

/-- The part `n` of `N = q^e n` prime to `q`. -/
def core (q N : ℕ) : ℕ :=
  if h : q ≠ 1 ∧ N ≠ 0 then (Nat.exists_eq_pow_mul_and_not_dvd h.2 q h.1).choose_spec.choose
  else N

theorem core_spec {q N : ℕ} (hq : q ≠ 1) (hN : N ≠ 0) :
    ¬ q ∣ core q N ∧ N = q ^ lev q N * core q N := by
  have h : q ≠ 1 ∧ N ≠ 0 := ⟨hq, hN⟩
  unfold lev core
  rw [dite_eq_left h, dite_eq_left h]
  exact (Nat.exists_eq_pow_mul_and_not_dvd h.2 q h.1).choose_spec.choose_spec

/-! ### Rows -/

variable {K : Type*} [Field K] {Ω : Type*} [NormedField Ω] [Algebra K Ω]

/-- The coordinate row of a chain coordinate; zero outside the chain coordinates. -/
def crd (q r j k : ℕ) : II105.AffineRow K (ChainIndex q r) :=
  if h : j < r ∧ 0 < k ∧ ¬ q ∣ k then II105.coordinate ⟨(j, k), h⟩ else 0

theorem rowValue_crd {q r j k : ℕ} (h : j < r ∧ 0 < k ∧ ¬ q ∣ k) (v : ChainIndex q r → Ω) :
    II105.rowValue (crd (K := K) q r j k) v = v ⟨(j, k), h⟩ := by
  rw [crd, dite_eq_left h, II105.coordinateValue]

theorem rowValue_const {C : Type*} (a : K) (v : C → Ω) :
    II105.rowValue ((a, 0) : II105.AffineRow K C) v = algebraMap K Ω a := by
  simp [II105.rowValue]

/-- `Σ_d T_j[d] · (coordinate (j, n d))`. -/
def chainSum (q r : ℕ) (T : ℕ → ℕ →₀ ℚ) (j n : ℕ) : II105.AffineRow K (ChainIndex q r) :=
  ∑ d ∈ (T j).support, ((T j d : ℚ) : K) • crd q r j (n * d)

/-- One step of (mixed:chain) at level `h`. -/
def chainStep (q : ℕ) (T : ℕ → ℕ →₀ ℚ) (α : K) {r : ℕ} (h : ℕ) :
    ChainIndex q r → II105.AffineRow K (ChainIndex q r)
  | ⟨(0, n), _⟩ => (α ^ (q ^ h * n) / (1 - α ^ (q ^ h * n)), 0) + chainSum q r T 0 n
  | ⟨(j + 1, n), _⟩ => chainSum q r T (j + 1) n + crd q r j n

theorem rowValue_chainSum [CharZero K] {q r : ℕ} (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (α : K) (h j n : ℕ)
    (hj : j < r) (hn : 0 < n ∧ ¬ q ∣ n) :
    II105.rowValue (chainSum (K := K) q r T j n) (chainValue Ω q T α (h + 1)) =
      ∑ d ∈ (T j).support.erase 0, algebraMap K Ω ((op (T j) : ArithmeticFunction K) d) *
        ev (U q T j : ArithmeticFunction K) ((algebraMap K Ω α ^ (q ^ h * n)) ^ (q * d)) := by
  have herase : (T j).support.erase 0 = (T j).support :=
    Finset.erase_eq_of_notMem (fun h0 => lt_irrefl 0 (hT j 0 h0).1)
  rw [chainSum, II105.sum_rows, herase]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hl := label_mul hn (hT j d hd)
  rw [II105.scalar_row, rowValue_crd ⟨hj, hl⟩, algebraMap_op _ (hT j d hd).1.ne', map_ratCast]
  dsimp only [chainValue]
  rw [← pow_mul, show q ^ (h + 1) * (n * d) = q ^ h * n * (q * d) by ring]

theorem chainStep_value [CompleteSpace Ω] [CharZero K] {q r : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q)
    {α : K} (hα : ‖algebraMap K Ω α‖ < 1) (h : ℕ) (x : ChainIndex q r) :
    chainValue Ω q T α h x = II105.rowValue (chainStep q T α h x) (chainValue Ω q T α (h + 1)) := by
  obtain ⟨⟨j, n⟩, hj, hn, hqn⟩ := x
  have hq0 : q ≠ 0 := by omega
  have hβ : ‖algebraMap K Ω α ^ (q ^ h * n)‖ < 1 :=
    norm_pow_lt hα (Nat.mul_ne_zero (pow_ne_zero _ hq0) hn.ne')
  rcases j with _ | j
  · show ev (U q T 0 : ArithmeticFunction K) (algebraMap K Ω α ^ (q ^ h * n)) =
      II105.rowValue ((α ^ (q ^ h * n) / (1 - α ^ (q ^ h * n)), 0) + chainSum q r T 0 n)
        (chainValue Ω q T α (h + 1))
    rw [ev_U_zero hq T hβ, II105.sum_add_row, rowValue_const,
      rowValue_chainSum T hT α h 0 n hj ⟨hn, hqn⟩]
    simp only [map_div₀, map_sub, map_one, map_pow]
  · show ev (U q T (j + 1) : ArithmeticFunction K) (algebraMap K Ω α ^ (q ^ h * n)) =
      II105.rowValue (chainSum q r T (j + 1) n + crd q r j n) (chainValue Ω q T α (h + 1))
    rw [ev_U_succ hq T j hβ, II105.sum_add_row, rowValue_chainSum T hT α h (j + 1) n hj ⟨hn, hqn⟩,
      rowValue_crd ⟨by omega, hn, hqn⟩, add_comm (ev (U q T j : ArithmeticFunction K) _)]
    congr 1
    dsimp only [chainValue]
    rw [← pow_mul, show q ^ (h + 1) * n = q ^ h * n * q by ring]

/-- The row of `U_j(β^N)` at level `H`. -/
def transportRow (q : ℕ) (T : ℕ → ℕ →₀ ℚ) (α : K) (r H j N : ℕ) :
    II105.AffineRow K (ChainIndex q r) :=
  if hx : j < r ∧ 0 < core q N ∧ ¬ q ∣ core q N then
    II105.advance (chainStep q T α) (lev q N) ⟨(j, core q N), hx⟩ (H - lev q N)
  else 0

theorem transportRow_value [CompleteSpace Ω] [CharZero K] {q : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q)
    {α : K} (hα : ‖algebraMap K Ω α‖ < 1) {r H j N : ℕ} (hj : j < r) (hN : N ≠ 0)
    (hH : lev q N ≤ H) :
    II105.rowValue (transportRow q T α r H j N) (chainValue Ω q T α H) =
      ev (U q T j : ArithmeticFunction K) (algebraMap K Ω α ^ N) := by
  obtain ⟨hc, he⟩ := core_spec (by omega : q ≠ 1) hN
  have hcpos : 0 < core q N := Nat.pos_of_ne_zero (fun h0 => hN (by rw [he, h0, mul_zero]))
  have hx : j < r ∧ 0 < core q N ∧ ¬ q ∣ core q N := ⟨hj, hcpos, hc⟩
  rw [transportRow, dite_eq_left hx]
  have hadv := II105.advanceValue (chainStep q T α) (chainValue Ω q T α)
    (fun h x => chainStep_value hq T hT hα h x) (lev q N) ⟨(j, core q N), hx⟩ (H - lev q N)
  rw [Nat.add_sub_of_le hH] at hadv
  rw [hadv]
  dsimp only [chainValue]
  rw [← he]

/-- The row of `W_i(β^n)` at level `H`. -/
def wTransport (q : ℕ) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (α : K) (r H i n : ℕ) :
    II105.AffineRow K (ChainIndex q r) :=
  ∑ j ∈ range (i + 1), ∑ d ∈ (letters_newton (K := K) T hT i j).1.toFinset,
    (newton T i j : ArithmeticFunction K) d • transportRow q T α r H j (n * d)

/-- A level from which the row of `W_i(β^n)` can be transported. -/
def wLevel (K : Type*) [Field K] (q : ℕ) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (i n : ℕ) : ℕ :=
  (range (i + 1)).sup fun j =>
    (letters_newton (K := K) T hT i j).1.toFinset.sup fun d => lev q (n * d)

theorem wTransport_value [CompleteSpace Ω] [CharZero K] {q r : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q)
    {α : K} (hα : ‖algebraMap K Ω α‖ < 1) {H i n : ℕ} (hi : i < r) (hn : n ≠ 0)
    (hH : wLevel K q T hT i n ≤ H) :
    II105.rowValue (wTransport q T hT α r H i n) (chainValue Ω q T α H) =
      ev (W q (T i) : ArithmeticFunction K) (algebraMap K Ω α ^ n) := by
  rw [ev_W_expand hq T hT i hα hn, wTransport, II105.sum_rows]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [II105.sum_rows]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hjr : j < r := by
    have := Finset.mem_range.mp hj
    omega
  have hd' := (letters_newton (K := K) T hT i j).mem hd
  have hle : lev q (n * d) ≤ H := by
    refine le_trans ?_ hH
    refine le_trans ?_ (Finset.le_sup (f := fun j =>
      (letters_newton (K := K) T hT i j).1.toFinset.sup fun d => lev q (n * d)) hj)
    exact Finset.le_sup (f := fun d => lev q (n * d)) hd
  rw [II105.scalar_row, transportRow_value hq T hT hα hjr (Nat.mul_ne_zero hn hd'.1.ne') hle]

/-- Finitely many rows give an affine formula in finitely many distinct coordinates. -/
theorem affine_of_rows {C L : Type*} [Field L] [Algebra K L] {m : ℕ}
    (R : Fin m → II105.AffineRow K C) (v : C → L) :
    ∃ (d : ℕ) (e : Fin d ↪ C) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
      ∀ k, II105.rowValue (R k) v = algebraMap K L (b k) + ∑ a, algebraMap K L (M k a) * v (e a) := by
  classical
  let cols := Finset.univ.biUnion (fun k => (R k).2.support)
  let en : Fin cols.card ≃ ↥cols := (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
  let em : Fin cols.card ↪ C := en.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨cols.card, em, fun k => (R k).1, fun k a => (R k).2 (em a), fun k => ?_⟩
  unfold II105.rowValue Finsupp.sum
  congr 1
  let f (j : C) := algebraMap K L ((R k).2 j) * v j
  change (∑ j ∈ (R k).2.support, f j) = ∑ a, f ((en a).val)
  calc
    _ = ∑ j ∈ cols, f j := by
      apply Finset.sum_subset (Finset.subset_biUnion_of_mem (fun k => (R k).2.support)
        (Finset.mem_univ k))
      intro j _ hj
      dsimp [f]
      rw [Finsupp.notMem_support_iff.mp hj, map_zero, zero_mul]
    _ = ∑ j : ↥cols, f j.val := (Finset.sum_coe_sort cols f).symm
    _ = _ := (en.sum_comp (fun j => f j.val)).symm

/-- The chain side of (i): every finite list of values `W_i(α^n)`, `n ≥ 1`, is an
affine image of distinct chain coordinates at every level `H ≥ H₀`. -/
theorem chain_affine [CompleteSpace Ω] [CharZero K] {q r : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q)
    {α : K} (hα : ‖algebraMap K Ω α‖ < 1) {m : ℕ} (c : Fin m → Fin r × ℕ)
    (hc : ∀ k, 0 < (c k).2) :
    ∃ H₀ : ℕ, ∀ H, H₀ ≤ H → ∃ (d : ℕ) (e : Fin d ↪ ChainIndex q r) (b : Fin m → K)
      (M : Matrix (Fin m) (Fin d) K), ∀ k,
        ev (W q (T (c k).1.val) : ArithmeticFunction K) (algebraMap K Ω α ^ (c k).2) =
          algebraMap K Ω (b k) + ∑ a, algebraMap K Ω (M k a) * chainValue Ω q T α H (e a) := by
  refine ⟨Finset.univ.sup fun k => wLevel K q T hT (c k).1.val (c k).2, fun H hH => ?_⟩
  obtain ⟨d, e, b, M, hf⟩ := affine_of_rows (L := Ω)
    (fun k => wTransport q T hT α r H (c k).1.val (c k).2) (chainValue Ω q T α H)
  refine ⟨d, e, b, M, fun k => ?_⟩
  rw [← hf k, wTransport_value hq T hT hα (c k).1.isLt (hc k).ne'
    ((Finset.le_sup (f := fun k => wLevel K q T hT (c k).1.val (c k).2)
      (Finset.mem_univ k)).trans hH)]

end CandidateII.Mixed
