import CandidateII.Zeros.JetDepth
import CandidateII.Zeros.Ratios

/-!
# Theorem 6.1 (uniform depth) as printed (Article II, label `profiles:depth`)

* `PrintedDepth a H`: `H` is the number of the theorem, with its data `L`, `U`, `C₀`, `p`, `s` clause by clause.
* `printedDepth_exists`: for every admissible choice of `C₀` and of the prime `p ∣ q` there is such an `H`. The least `s` exists by the
  finite comparison of Section 6.1 (`ratioDen_eq`).
* `uniform_depth`: **Theorem 6.1**, for every point, every jet cutoff `J` and every finite set of labels.
* `uniform_depth_functionals`: the same for all finitely supported rows of functionals on `K[[u]]` that kill `u^{J+1}`
  (`II228.theorem61`).

The proof is in `Core/Transport191.lean` and `Core/Depth228.lean`; the rows of values are in `ValueTransport.lean`, the jets in
`JetDepth.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II195 II222 II228 II229 Finset
open scoped Classical Matrix

section Depth
variable {K : Type} [Field K] [Algebra K ℂ] {q m M : ℕ} (a : Alphabet K q m M)

/-- The values `-log|y|` on a set of points. -/
def logModuli (Z : Set ℂ) : Set ℝ := (fun y : ℂ => -Real.log ‖y‖) '' Z

/-- The condition on `s` in Theorem 6.1: `s ν_p(q) ≥ |ν_p(i/j)|` for every reduced ratio `i/j` such that `y = t^i`, `y' = t^j` for
some `y, y' ∈ Z_M` and some `t` in the punctured disc. -/
def ComparisonBound (p s : ℕ) : Prop :=
  ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → ∀ i j : ℕ, 0 < i → 0 < j → i.Coprime j → t ^ i ∈ zeros a M → t ^ j ∈ zeros a M →
    |(i.factorization p : ℤ) - j.factorization p| ≤ ((s * q.factorization p : ℕ) : ℤ)

/-- The number `H` of Theorem 6.1 for the choices `C₀` and `p`, when `Z_m` and `Z_M` are not empty:
`H = 1 + s + max{k ≥ 0 : (M/m)^k ≤ C₀ (qm)^s}`. -/
structure DepthData (C₀ p H : ℕ) : Prop where
  lo : zeros a m ≠ ∅
  hi : zeros a M ≠ ∅
  one_le : 1 ≤ C₀
  ratio : ∃ L U : ℝ, IsLeast (logModuli (zeros a m)) L ∧ IsGreatest (logModuli (zeros a M)) U ∧ U / L ≤ C₀
  prime : p.Prime
  dvd : p ∣ q
  depth : ∃ s k : ℕ, IsLeast {s | ComparisonBound a p s} s ∧
    IsGreatest {k : ℕ | ((M : ℝ) / m) ^ k ≤ C₀ * ((q : ℝ) * m) ^ s} k ∧ H = 1 + s + k

/-- `H` is the depth of Theorem 6.1: `1` if `Z_m` or `Z_M` is empty, and otherwise the number of `DepthData` for some admissible
choice of `C₀` and `p`. -/
def PrintedDepth (H : ℕ) : Prop :=
  ((zeros a m = ∅ ∨ zeros a M = ∅) ∧ H = 1) ∨ ∃ C₀ p : ℕ, DepthData a C₀ p H

variable {a}

theorem PrintedDepth.bound {H : ℕ} (h : PrintedDepth a H) : Bound a H := by
  rcases h with ⟨h | h, -⟩ | ⟨C₀, p, d⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  obtain ⟨L, U, ⟨⟨y, hy, ey⟩, low⟩, ⟨-, up⟩, hC⟩ := d.ratio
  obtain ⟨s, k, ⟨hs, -⟩, ⟨-, hk⟩, rfl⟩ := d.depth
  have hL : 0 < L := by
    rw [← ey]
    exact neg_pos.mpr (Real.log_neg hy.1 hy.2.1)
  refine Or.inr (Or.inr ⟨p, s, k, L, U, C₀, d.prime, d.dvd, hL, (div_le_iff₀ hL).mp hC,
    fun y hy => low ⟨y, hy, rfl⟩, fun y hy => up ⟨y, hy, rfl⟩, ?_, fun i hi => hk hi, rfl⟩)
  intro t h0 h1 i j hi hj cop zi zj
  have h := (abs_le.mp (hs t h0 h1 i j hi hj cop zi zj)).1
  omega

variable (a)

/-- For every admissible choice of `C₀` and `p` the depth `H` exists. -/
theorem depthData_exists (hq : 2 ≤ q) (lt : m < M) (nz : a.A M ≠ 0) (h1 : zeros a m ≠ ∅) (h2 : zeros a M ≠ ∅) {C₀ p : ℕ}
    (one : 1 ≤ C₀) (hC : ∃ L U : ℝ, IsLeast (logModuli (zeros a m)) L ∧ IsGreatest (logModuli (zeros a M)) U ∧ U / L ≤ C₀)
    (hp : p.Prime) (pd : p ∣ q) : ∃ H, DepthData a C₀ p H := by
  have f2 := finite_zeros a nz
  have hv : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp pd
  let T := f2.toFinset ×ˢ f2.toFinset
  let s0 := T.sup (fun w => (ratioDen w.1 w.2).factorization p)
  have hs0 : ComparisonBound a p s0 := by
    intro t t0 t1 i j hi hj cop zi zj
    have mi := f2.mem_toFinset.mpr zi
    have mj := f2.mem_toFinset.mpr zj
    have h3 : (ratioDen (t ^ i) (t ^ j)).factorization p ≤ s0 :=
      le_sup (f := fun w : ℂ × ℂ => (ratioDen w.1 w.2).factorization p) (b := (t ^ i, t ^ j)) (mem_product.mpr ⟨mi, mj⟩)
    have h4 : (ratioDen (t ^ j) (t ^ i)).factorization p ≤ s0 :=
      le_sup (f := fun w : ℂ × ℂ => (ratioDen w.1 w.2).factorization p) (b := (t ^ j, t ^ i)) (mem_product.mpr ⟨mj, mi⟩)
    rw [ratioDen_eq t0 t1 hj cop] at h3
    rw [ratioDen_eq t0 t1 hi cop.symm] at h4
    have h5 : s0 ≤ s0 * q.factorization p := Nat.le_mul_of_pos_right _ hv
    rw [abs_le]
    constructor <;> omega
  let s := sInf {s | ComparisonBound a p s}
  have hs : IsLeast {s | ComparisonBound a p s} s := ⟨Nat.sInf_mem ⟨s0, hs0⟩, fun _ h => Nat.sInf_le h⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast a.pm
  have hr : (1 : ℝ) < (M : ℝ) / m := by
    rw [one_lt_div (Nat.cast_pos.mpr a.pm)]
    exact_mod_cast lt
  have big : (1 : ℝ) ≤ C₀ * ((q : ℝ) * m) ^ s := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast one) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hq1 hm))
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C₀ * ((q : ℝ) * m) ^ s) hr
  have bd : BddAbove {k : ℕ | ((M : ℝ) / m) ^ k ≤ C₀ * ((q : ℝ) * m) ^ s} := by
    refine ⟨N, fun k hk => ?_⟩
    by_contra! hlt
    exact absurd (hk.trans_lt hN) (not_lt.mpr (pow_le_pow_right₀ hr.le hlt.le))
  have ne : {k : ℕ | ((M : ℝ) / m) ^ k ≤ C₀ * ((q : ℝ) * m) ^ s}.Nonempty := ⟨0, by simpa using big⟩
  exact ⟨_, h1, h2, one, hC, hp, pd, s, _, hs, ⟨Nat.sSup_mem ne bd, fun _ h => le_csSup bd h⟩, rfl⟩

/-- **The depth of Theorem 6.1 exists** for the alphabets of Section 6. -/
theorem printedDepth_exists (hq : 2 ≤ q) (lt : m < M) (lo : a.A m ≠ 0) (hi : a.A M ≠ 0) : ∃ H, PrintedDepth a H := by
  by_cases h1 : zeros a m = ∅
  · exact ⟨1, Or.inl ⟨Or.inl h1, rfl⟩⟩
  by_cases h2 : zeros a M = ∅
  · exact ⟨1, Or.inl ⟨Or.inr h2, rfl⟩⟩
  obtain ⟨y1, hy1, min⟩ := Set.exists_min_image _ (fun y : ℂ => -Real.log ‖y‖) (finite_zeros a lo)
    (Set.nonempty_iff_ne_empty.mpr h1)
  obtain ⟨y2, hy2, max⟩ := Set.exists_max_image _ (fun y : ℂ => -Real.log ‖y‖) (finite_zeros a hi)
    (Set.nonempty_iff_ne_empty.mpr h2)
  have l1 : IsLeast (logModuli (zeros a m)) (-Real.log ‖y1‖) :=
    ⟨⟨y1, hy1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact min y hy⟩
  have l2 : IsGreatest (logModuli (zeros a M)) (-Real.log ‖y2‖) :=
    ⟨⟨y2, hy2, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact max y hy⟩
  obtain ⟨H, hH⟩ := depthData_exists a hq lt hi h1 h2
    (C₀ := ⌈-Real.log ‖y2‖ / -Real.log ‖y1‖⌉₊ + 1) (p := q.minFac) (Nat.le_add_left 1 _)
    ⟨_, _, l1, l2, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)⟩
    (Nat.minFac_prime (by omega)) (Nat.minFac_dvd q)
  exact ⟨H, Or.inr ⟨_, _, hH⟩⟩

variable [CharZero K]

/-- **Theorem 6.1** (uniform depth). Let `H` be as in `PrintedDepth`. For every point `x`, every jet cutoff `J` and every finite set
`S` of labels prime to `q`, the left kernel of the transport matrix `T_h(x)` of the jets, on the rows `(n,j)`, `n ∈ S`, `j ≤ J`, is the
same for all `h ≥ H`. Every finitely supported row has its labels in some `S`. -/
theorem uniform_depth {H : ℕ} (hH : PrintedDepth a H) {x : K} (hx : disk x) (J : ℕ) (S : Finset (Lab q)) {h : ℕ}
    (hh : H ≤ h) (c : S × Fin (J + 1) → K) :
    (jetMatrix a x h S (J + 1))ᵀ *ᵥ c = 0 ↔ (jetMatrix a x H S (J + 1))ᵀ *ᵥ c = 0 :=
  jetKernel_stable a hx hH.bound hh S (J + 1) c

omit [CharZero K] in
/-- **Theorem 6.1 for rows of functionals**: a row is a finitely supported family of functionals on `K[[u]]`, one for each label prime
to `q`, that kill `u^{J+1} K[[u]]`, and `z = x + ⋯` is any series with constant term `x`, for example `x exp u`. -/
theorem uniform_depth_functionals {H : ℕ} (hH : PrintedDepth a H) {x : K} (hx : disk x) {z : PowerSeries K}
    (hz : PowerSeries.constantCoeff z = x) (J : ℕ) {h : ℕ} (hh : H ≤ h) :
    II228.kernel a z J h = II228.kernel a z J H :=
  II228.theorem61 a z x hx.1 hx.2 hz H hH.bound J h hh

end Depth

end CandidateII.Zeros
