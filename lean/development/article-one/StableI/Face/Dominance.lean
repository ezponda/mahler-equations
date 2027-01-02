import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Valuation dominance for determinants of ray matrices

This file proves the elementary determinant criterion behind Lemma 7.4
(`rayminors`) of an earlier edition of Article I, in a form that uses only Mathlib.

The matrix has entries `A u i = c u i * β i ^ k u i`: column `i` belongs to an
integer base `β i ≥ 1` (the base `1` is the constant column), row `u` sits at a
level `ρ u` with logarithmic position `T (ρ u)`, the exponents `k u i` are
chosen so that `β i ^ k u i` has logarithm close to `T (ρ u)`, and the
coefficients `c u i` are nonzero and bounded.

At a prime `ℓ` the column `i` has the weight `w i ℓ`, the share of `log β i`
carried by `ℓ`. Two hypotheses do the work.

* *Coordinatewise separation of weights*: at every prime of `P`, a positive
  weight differs from every other weight in the same coordinate by at least
  `Δ` (this includes the comparison with zero).
* *A top-heavy schedule*: the gap between a level and the next one dominates,
  by the factor `n / Δ`, the whole spread of the levels above it, plus a
  constant `K` that absorbs rounding, coefficients and the factorial.

The proof expands the determinant along the lowest row. At a prime of a
nontrivial column, the column of largest weight gives the unique term of
minimal `ℓ`-adic valuation, so the expansion cannot vanish. The cofactor of
that term is nonzero by induction, and its valuation is controlled by
factoring out of each column the largest power of its base common to the
remaining rows and bounding the quotient determinant by Hadamard's crude
estimate. Distinctness of whole valuation profiles would not be enough here:
the argument uses separation within each coordinate.

The printed proof divides columns by powers of the bases and argues with
rational entries. Here the same estimate is obtained with integer entries, by
factoring out the common power of each base from the cofactor.
-/

namespace StableI.Face

open Matrix Finset Real

/-- A finite sum of integers with one nonzero term whose `ℓ`-adic valuation is
smaller than that of every other term does not vanish. -/
theorem sum_ne_zero_of_dominant {m : ℕ} (t : Fin (m + 1) → ℤ) (i : Fin (m + 1)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (ht : t i ≠ 0)
    (dv : ∀ j, j ≠ i → ℓ ^ ((t i).natAbs.factorization ℓ + 1) ∣ (t j).natAbs) :
    ∑ j, t j ≠ 0 := by
  intro h
  rw [Fin.sum_univ_succAbove t i] at h
  have rest : ((ℓ ^ ((t i).natAbs.factorization ℓ + 1) : ℕ) : ℤ) ∣
      ∑ j : Fin m, t (i.succAbove j) :=
    Finset.dvd_sum fun j _ => Int.natCast_dvd.mpr (dv _ (Fin.succAbove_ne i j))
  have e : -(∑ j : Fin m, t (i.succAbove j)) = t i := by linarith
  have self := (dvd_neg).mpr rest
  rw [e] at self
  exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ht) hℓ
    (Int.natCast_dvd.mp self)

/-- The `ℓ`-adic valuation of a nonzero integer, times `log ℓ`, is at most the
logarithm of its absolute value. -/
theorem factorization_mul_log_le {x : ℤ} (hx : x ≠ 0) (ℓ : ℕ) (hℓ : 1 < ℓ) :
    (x.natAbs.factorization ℓ : ℝ) * log ℓ ≤ log |(x : ℝ)| := by
  have le : ((ℓ ^ x.natAbs.factorization ℓ : ℕ) : ℝ) ≤ (x.natAbs : ℝ) :=
    Nat.cast_le.mpr (Nat.ordProj_le ℓ (Int.natAbs_ne_zero.mpr hx))
  have pos : (0 : ℝ) < ((ℓ ^ x.natAbs.factorization ℓ : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < ℓ) _
  rw [Nat.cast_natAbs, Int.cast_abs] at le
  rw [← log_pow, ← Nat.cast_pow]
  exact log_le_log pos le

/-- An integer square matrix with entries at most `X` in absolute value has
determinant at most `m! X^m` in absolute value. -/
theorem abs_det_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) {X : ℝ}
    (h : ∀ u i, |(B u i : ℝ)| ≤ X) : |((B.det : ℤ) : ℝ)| ≤ m.factorial * X ^ m := by
  have e := Matrix.det_le (abv := AbsoluteValue.abs) (A := B.map fun x => (x : ℝ)) (x := X)
    (fun u i => by simpa using h u i)
  rw [Int.cast_det]
  simpa [nsmul_eq_mul] using e

/-- **Valuation dominance.** See the module documentation for the meaning of
the data. The sizes of all matrices are at most `n + 1`, the levels lie in
`[0, N]`, `T` is the logarithmic position of a level, and `lam` bounds the
rounding of the exponents. -/
theorem det_ne_zero_of_dominance (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (n N : ℕ) (T : ℕ → ℝ) (hT : Monotone T) {Δ lam C K : ℝ}
    (pΔ : 0 ≤ Δ) (plam : 0 ≤ lam) (pC : 1 ≤ C)
    (hK : ∀ ℓ ∈ P, (4 + 2 * n) * lam + (n + 1) * log C + log n.factorial + log ℓ ≤ K)
    (hier : ∀ r < N, n * (T N - T (r + 1)) + K ≤ Δ * (T (r + 1) - T r)) :
    ∀ s ≤ n + 1, ∀ (A : Matrix (Fin s) (Fin s) ℤ) (β : Fin s → ℕ) (w : Fin s → ℕ → ℝ)
      (ρ : Fin s → ℕ) (k : Fin s → Fin s → ℕ) (c : Fin s → Fin s → ℤ),
      (∀ i, 0 < β i) → (∀ i ℓ, 0 ≤ w i ℓ) →
      (∀ i j, i ≠ j → 1 < β i ∨ 1 < β j) →
      (∀ i, 1 < β i → ∃ ℓ ∈ P, 0 < w i ℓ) →
      (∀ i j, i ≠ j → ∀ ℓ ∈ P, 0 < w i ℓ → Δ ≤ |w i ℓ - w j ℓ|) →
      Function.Injective ρ → (∀ u, ρ u ≤ N) →
      (∀ u i, c u i ≠ 0 ∧ ((c u i).natAbs : ℝ) ≤ C) →
      (∀ u i, A u i = c u i * (β i : ℤ) ^ k u i) →
      (∀ u i, ∀ ℓ ∈ P,
        |(k u i : ℝ) * ((β i).factorization ℓ : ℝ) * log ℓ - T (ρ u) * w i ℓ| ≤ lam) →
      (∀ u i, 1 < β i → |(k u i : ℝ) * log (β i) - T (ρ u)| ≤ lam) →
      A.det ≠ 0 := by
  intro s
  induction s with
  | zero => intro _ A _ _ _ _ _; simp
  | succ m ih =>
  intro hs A β w ρ k c hβ hw hnt hpos hgap hρ hρN hc hA happ hsize
  rcases m with _ | m
  · rw [det_fin_one, hA]
    exact mul_ne_zero (hc 0 0).1 (pow_ne_zero _ (by exact_mod_cast (hβ 0).ne'))
  -- The lowest row, a prime of a nontrivial column, and the column of largest weight.
  obtain ⟨r, -, hr⟩ := exists_min_image univ ρ univ_nonempty
  obtain ⟨i₀, hi₀⟩ : ∃ i, 1 < β i := by
    rcases hnt 0 1 (by simp) with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  obtain ⟨ℓ, hℓP, hℓw⟩ := hpos i₀ hi₀
  have hℓ := hP ℓ hℓP
  have lℓ : 0 < log (ℓ : ℝ) := log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => w i ℓ) univ_nonempty
  have wi : 0 < w i ℓ := hℓw.trans_le (hi i₀ (mem_univ _))
  have gap : ∀ j, j ≠ i → Δ ≤ w i ℓ - w j ℓ := by
    intro j hj
    have g := hgap i j (Ne.symm hj) ℓ hℓP wi
    rwa [abs_of_nonneg (sub_nonneg.mpr (hi j (mem_univ _)))] at g
  -- The rows of the cofactors and their lowest level.
  obtain ⟨r', -, hr'⟩ := exists_min_image univ (fun u => ρ (r.succAbove u)) univ_nonempty
  have above (u : Fin (m + 1)) : ρ r + 1 ≤ ρ (r.succAbove u) := by
    have h₁ := hr (r.succAbove u) (mem_univ _)
    have h₂ : ρ (r.succAbove u) ≠ ρ r := fun e => Fin.succAbove_ne r u (hρ e)
    omega
  have rN : ρ r < N := Nat.lt_of_lt_of_le (above r') (hρN _)
  have h01 : T (ρ r) ≤ T (ρ r + 1) := hT (Nat.le_succ _)
  have h1' : T (ρ r + 1) ≤ T (ρ (r.succAbove r')) := hT (above r')
  have hlow (u : Fin (m + 1)) : T (ρ (r.succAbove r')) ≤ T (ρ (r.succAbove u)) :=
    hT (hr' u (mem_univ _))
  have htop (u : Fin (m + 2)) : T (ρ u) ≤ T N := hT (hρN u)
  -- The common exponent of each column over the rows of the cofactors.
  let κ : Fin (m + 2) → ℕ := fun i => univ.inf' univ_nonempty fun u => k (r.succAbove u) i
  have κle (i : Fin (m + 2)) (u : Fin (m + 1)) : κ i ≤ k (r.succAbove u) i := inf'_le _ (mem_univ u)
  have κeq (i : Fin (m + 2)) : ∃ u, κ i = k (r.succAbove u) i := by
    obtain ⟨u, -, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (m + 1)))
      fun u => k (r.succAbove u) i
    exact ⟨u, h⟩
  -- Factor the common powers out of every cofactor.
  let B (j : Fin (m + 2)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := of fun u i' =>
    c (r.succAbove u) (j.succAbove i') *
      (β (j.succAbove i') : ℤ) ^ (k (r.succAbove u) (j.succAbove i') - κ (j.succAbove i'))
  let Q (j : Fin (m + 2)) : ℕ := ∏ i', β (j.succAbove i') ^ κ (j.succAbove i')
  have minor (j : Fin (m + 2)) :
      (A.submatrix r.succAbove j.succAbove).det = (Q j : ℤ) * (B j).det := by
    have e : A.submatrix r.succAbove j.succAbove = of fun u i' =>
        (fun i' => (β (j.succAbove i') : ℤ) ^ κ (j.succAbove i')) i' * B j u i' := by
      ext u i'
      simp only [submatrix_apply, of_apply, hA, B]
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (κle _ _)]
    rw [e, det_mul_row]
    simp [Q]
  have Qpos (j : Fin (m + 2)) : 0 < Q j :=
    prod_pos fun i' _ => pow_pos (hβ _) _
  -- The valuation of the common factors.
  let α (i : Fin (m + 2)) : ℕ := (β i).factorization ℓ
  have Qval (j : Fin (m + 2)) :
      (Q j).factorization ℓ = ∑ i', κ (j.succAbove i') * α (j.succAbove i') := by
    simp only [Q]
    rw [Nat.factorization_prod fun i' _ => (pow_pos (hβ _) _).ne']
    simp [Nat.factorization_pow, α]
  let Kt : ℕ := ∑ i, κ i * α i
  have Qsplit (j : Fin (m + 2)) : (Q j).factorization ℓ + κ j * α j = Kt := by
    rw [Qval, add_comm]
    exact (Fin.sum_univ_succAbove (fun i => κ i * α i) j).symm
  -- The cofactor of the dominant column is nonzero, by induction.
  have hmi : (A.submatrix r.succAbove i.succAbove).det ≠ 0 := by
    refine ih (by omega) _ (β ∘ i.succAbove) (w ∘ i.succAbove) (ρ ∘ r.succAbove)
      (fun u i' => k (r.succAbove u) (i.succAbove i')) (fun u i' => c (r.succAbove u) (i.succAbove i'))
      (fun _ => hβ _) (fun _ _ => hw _ _) ?_ (fun _ h => hpos _ h) ?_
      (hρ.comp (Fin.succAbove_right_injective)) (fun _ => hρN _) (fun _ _ => hc _ _)
      (fun _ _ => hA _ _) (fun _ _ => happ _ _) (fun _ _ h => hsize _ _ h)
    · intro a b ab
      exact hnt _ _ (fun e => ab (Fin.succAbove_right_injective e))
    · intro a b ab
      exact hgap _ _ (fun e => ab (Fin.succAbove_right_injective e))
  have hBi : (B i).det ≠ 0 := by
    intro z
    apply hmi
    rw [minor, z, mul_zero]
  -- Size of the quotient cofactor.
  let X₀ := C * exp (T N - T (ρ r + 1) + 2 * lam)
  have entry (u i' : Fin (m + 1)) : |(B i u i' : ℝ)| ≤ X₀ := by
    simp only [B, of_apply, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_pow, Nat.abs_cast]
    have hc' : |((c (r.succAbove u) (i.succAbove i') : ℤ) : ℝ)| ≤ C := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact (hc _ _).2
    have pw : ((β (i.succAbove i') : ℝ)) ^ (k (r.succAbove u) (i.succAbove i') - κ (i.succAbove i')) ≤
        exp (T N - T (ρ r + 1) + 2 * lam) := by
      rcases Nat.lt_or_ge 1 (β (i.succAbove i')) with big | small
      · obtain ⟨u₀, e₀⟩ := κeq (i.succAbove i')
        have b₁ := (abs_le.mp (hsize (r.succAbove u) (i.succAbove i') big)).2
        have b₂ := (abs_le.mp (hsize (r.succAbove u₀) (i.succAbove i') big)).1
        have l₀ := hT (above u₀)
        have l₁ := htop (r.succAbove u)
        have lb : 0 < (β (i.succAbove i') : ℝ) := by exact_mod_cast hβ _
        rw [← exp_log (pow_pos lb _), log_pow, Nat.cast_sub (κle _ _)]
        apply exp_le_exp.mpr
        rw [e₀]
        nlinarith
      · have one : β (i.succAbove i') = 1 := le_antisymm small (hβ _)
        rw [one, Nat.cast_one, one_pow]
        apply one_le_exp
        have := htop (r.succAbove r')
        have := hT (above r')
        nlinarith
    exact mul_le_mul hc' pw (by positivity) (by linarith)
  have X₀pos : 1 ≤ X₀ := one_le_mul_of_one_le_of_one_le pC
    (one_le_exp (by have := htop (r.succAbove r'); have := hT (above r'); nlinarith))
  have detB := abs_det_le (B i) entry
  have logB : log |(((B i).det : ℤ) : ℝ)| ≤ log n.factorial + n * log X₀ := by
    have fpos : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have absPos : 0 < |(((B i).det : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hBi)
    have l := log_le_log absPos detB
    rw [log_mul fpos.ne' (pow_pos (by linarith) _).ne', log_pow] at l
    have f : log ((m + 1).factorial : ℝ) ≤ log n.factorial :=
      log_le_log fpos (by exact_mod_cast Nat.factorial_le (by omega))
    have lX : 0 ≤ log X₀ := log_nonneg X₀pos
    have mn : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right mn lX]
  have logX : log X₀ = log C + (T N - T (ρ r + 1) + 2 * lam) := by
    rw [log_mul (by linarith) (exp_pos _).ne', log_exp]
  -- The expansion along the lowest row.
  rw [det_succ_row A r]
  let t (j : Fin (m + 2)) : ℤ :=
    (-1) ^ ((r : ℕ) + (j : ℕ)) * A r j * (A.submatrix r.succAbove j.succAbove).det
  have tform (j : Fin (m + 2)) : (t j).natAbs =
      (c r j).natAbs * β j ^ k r j * (Q j * ((B j).det).natAbs) := by
    simp only [t, minor, hA, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_natCast]
  have cne (j : Fin (m + 2)) : (c r j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hc r j).1
  have βne (j : Fin (m + 2)) (e : ℕ) : β j ^ e ≠ 0 := (pow_pos (hβ j) e).ne'
  have Bne : ((B i).det).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hBi
  have ti : t i ≠ 0 := by
    intro z
    have := congrArg Int.natAbs z
    rw [tform] at this
    exact (mul_ne_zero (mul_ne_zero (cne i) (βne i _)) (mul_ne_zero (Qpos i).ne' Bne))
      (by simpa using this)
  have vti : (t i).natAbs.factorization ℓ =
      (c r i).natAbs.factorization ℓ + k r i * α i + (Q i).factorization ℓ +
        ((B i).det).natAbs.factorization ℓ := by
    rw [tform, Nat.factorization_mul (mul_ne_zero (cne i) (βne i _))
      (mul_ne_zero (Qpos i).ne' Bne), Nat.factorization_mul (cne i) (βne i _),
      Nat.factorization_mul (Qpos i).ne' Bne, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, α]
    ring
  -- The valuation inequality for every other column.
  have key (j : Fin (m + 2)) (hj : j ≠ i) :
      (t i).natAbs.factorization ℓ + 1 ≤ k r j * α j + (Q j).factorization ℓ := by
    rw [vti]
    have si := Qsplit i
    have sj := Qsplit j
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ lℓ
    -- Approximations.
    have a₁ := (abs_le.mp (happ r i ℓ hℓP)).2
    have a₃ := (abs_le.mp (happ r j ℓ hℓP)).1
    obtain ⟨u₀, e₀⟩ := κeq i
    have a₂ := (abs_le.mp (happ (r.succAbove u₀) i ℓ hℓP)).1
    have a₄ := (abs_le.mp (happ (r.succAbove r') j ℓ hℓP)).2
    have k₄ : (κ j : ℝ) * α j * log ℓ ≤ (k (r.succAbove r') j : ℝ) * α j * log ℓ := by
      have : (κ j : ℝ) ≤ k (r.succAbove r') j := by exact_mod_cast κle j r'
      have : (0 : ℝ) ≤ α j * log ℓ := by positivity
      nlinarith
    have w₂ : T (ρ (r.succAbove r')) * w i ℓ ≤ T (ρ (r.succAbove u₀)) * w i ℓ :=
      mul_le_mul_of_nonneg_right (hlow u₀) (hw _ _)
    -- Coefficient and quotient cofactor.
    have vc := factorization_mul_log_le (hc r i).1 ℓ hℓ.one_lt
    have cC : log |((c r i : ℤ) : ℝ)| ≤ log C := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (cne i)) (hc r i).2
    have vN := factorization_mul_log_le hBi ℓ hℓ.one_lt
    -- Dominance of the lowest gap.
    have prod : (T (ρ r + 1) - T (ρ r)) * Δ ≤ (T (ρ (r.succAbove r')) - T (ρ r)) * (w i ℓ - w j ℓ) :=
      mul_le_mul (by linarith) (gap j hj) pΔ (by linarith)
    have hH := hier (ρ r) rN
    have hKℓ := hK ℓ hℓP
    have cast_si : ((Q i).factorization ℓ : ℝ) + κ i * α i = Kt := by exact_mod_cast si
    have cast_sj : ((Q j).factorization ℓ : ℝ) + κ j * α j = Kt := by exact_mod_cast sj
    rw [e₀] at cast_si
    push_cast
    nlinarith
  refine sum_ne_zero_of_dominant t i hℓ ti fun j hj => ?_
  rw [tform j]
  refine dvd_trans (pow_dvd_pow ℓ (key j hj)) ?_
  have h₁ : ℓ ^ (k r j * α j) ∣ β j ^ k r j := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _)

end StableI.Face
