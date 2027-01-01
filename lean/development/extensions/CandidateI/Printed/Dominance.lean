import StableI.Face.Dominance

/-!
# The dominance lemma for matrices with zero entries

Article I, proof of Lemma 7.4 (`rayminors`, `phases.tex`, lines 563 to 600). The determinant
criterion `StableI.Face.det_ne_zero_of_dominance` asks for nonzero coefficients. The printed lemma
allows zero coefficients and asserts that a minor is nonzero whenever one product in its expansion is
nonzero. This file proves the criterion in that form.
-/

set_option autoImplicit false

namespace CandidateI.Printed

open Matrix Finset Real

/-- **Valuation dominance with zero coefficients.** The statement of
`StableI.Face.det_ne_zero_of_dominance` for coefficients that may vanish: the determinant is nonzero
whenever one product of its permutation expansion is nonzero. The proof expands along the lowest row
and compares only the terms with a nonzero entry and a nonzero cofactor. -/
theorem det_ne_zero_of_transversal (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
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
      (∀ u i, ((c u i).natAbs : ℝ) ≤ C) →
      (∀ u i, A u i = c u i * (β i : ℤ) ^ k u i) →
      (∀ u i, ∀ ℓ ∈ P,
        |(k u i : ℝ) * ((β i).factorization ℓ : ℝ) * log ℓ - T (ρ u) * w i ℓ| ≤ lam) →
      (∀ u i, 1 < β i → |(k u i : ℝ) * log (β i) - T (ρ u)| ≤ lam) →
      (∃ σ : Equiv.Perm (Fin s), ∀ u, A u (σ u) ≠ 0) → A.det ≠ 0 := by
  intro s
  induction s with
  | zero => intro _ A _ _ _ _ _; simp
  | succ m ih =>
  intro hs A β w ρ k c hβ hw hnt hpos hgap hρ hρN hc hA happ hsize ⟨σ, hσ⟩
  rcases m with _ | m
  · rw [det_fin_one]
    have e : σ 0 = 0 := Fin.ext (Nat.lt_one_iff.mp (σ 0).isLt)
    have := hσ 0
    rwa [e] at this
  -- The lowest row and the terms that do not vanish.
  obtain ⟨r, -, hr⟩ := exists_min_image univ ρ univ_nonempty
  have cof (j : Fin (m + 2))
      (h : ∃ σ' : Equiv.Perm (Fin (m + 1)), ∀ u, A (r.succAbove u) (j.succAbove (σ' u)) ≠ 0) :
      (A.submatrix r.succAbove j.succAbove).det ≠ 0 := by
    refine ih (by omega) _ (β ∘ j.succAbove) (w ∘ j.succAbove) (ρ ∘ r.succAbove)
      (fun u i' => k (r.succAbove u) (j.succAbove i')) (fun u i' => c (r.succAbove u) (j.succAbove i'))
      (fun _ => hβ _) (fun _ _ => hw _ _) ?_ (fun _ h => hpos _ h) ?_
      (hρ.comp (Fin.succAbove_right_injective)) (fun _ => hρN _) (fun _ _ => hc _ _)
      (fun _ _ => hA _ _) (fun _ _ => happ _ _) (fun _ _ h => hsize _ _ h) h
    · intro a b ab
      exact hnt _ _ (fun e => ab (Fin.succAbove_right_injective e))
    · intro a b ab
      exact hgap _ _ (fun e => ab (Fin.succAbove_right_injective e))
  let kept : Finset (Fin (m + 2)) :=
    univ.filter fun j => A r j ≠ 0 ∧ (A.submatrix r.succAbove j.succAbove).det ≠ 0
  have first : σ r ∈ kept := by
    refine mem_filter.mpr ⟨mem_univ _, hσ r, cof _ ?_⟩
    have away (u : Fin (m + 1)) : σ (r.succAbove u) ≠ σ r :=
      fun e => Fin.succAbove_ne r u (σ.injective e)
    choose g hg using fun u => Fin.exists_succAbove_eq (away u)
    have inj : Function.Injective g := fun u v e =>
      Fin.succAbove_right_injective (σ.injective ((hg u).symm.trans ((congrArg _ e).trans (hg v))))
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun u => ?_⟩
    change A (r.succAbove u) ((σ r).succAbove (g u)) ≠ 0
    rw [hg u]
    exact hσ _
  have dropped (j : Fin (m + 2)) (hj : j ∉ kept) :
      (-1) ^ ((r : ℕ) + (j : ℕ)) * A r j * (A.submatrix r.succAbove j.succAbove).det = 0 := by
    have : ¬ (A r j ≠ 0 ∧ (A.submatrix r.succAbove j.succAbove).det ≠ 0) :=
      fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
    by_cases z : A r j = 0
    · rw [z, mul_zero, zero_mul]
    · rw [not_ne_iff.mp fun h => this ⟨z, h⟩, mul_zero]
  by_cases single : ∀ j ∈ kept, j = σ r
  · -- one term
    rw [det_succ_row A r, Finset.sum_eq_single (σ r)]
    · obtain ⟨-, h₁, h₂⟩ := mem_filter.mp first
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h₁) h₂
    · exact fun j _ ne => dropped j fun h => ne (single j h)
    · exact fun h => absurd (mem_univ _) h
  push Not at single
  obtain ⟨j₁, hj₁, ne₁⟩ := single
  -- A prime of a nontrivial kept column, and the kept column of largest weight.
  obtain ⟨i₀, hi₀k, hi₀⟩ : ∃ i ∈ kept, 1 < β i := by
    rcases hnt j₁ (σ r) ne₁ with h | h
    exacts [⟨j₁, hj₁, h⟩, ⟨σ r, first, h⟩]
  obtain ⟨ℓ, hℓP, hℓw⟩ := hpos i₀ hi₀
  have hℓ := hP ℓ hℓP
  have lℓ : 0 < log (ℓ : ℝ) := log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨i, hik, hi⟩ := exists_max_image kept (fun i => w i ℓ) ⟨_, first⟩
  obtain ⟨-, entryNe, cofNe⟩ := mem_filter.mp hik
  have wi : 0 < w i ℓ := hℓw.trans_le (hi i₀ hi₀k)
  have gap : ∀ j ∈ kept, j ≠ i → Δ ≤ w i ℓ - w j ℓ := by
    intro j hjk hj
    have g := hgap i j (Ne.symm hj) ℓ hℓP wi
    rwa [abs_of_nonneg (sub_nonneg.mpr (hi j hjk))] at g
  have coefNe : c r i ≠ 0 := by
    intro z
    apply entryNe
    rw [hA, z, zero_mul]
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
  have hBi : (B i).det ≠ 0 := by
    intro z
    apply cofNe
    rw [minor, z, mul_zero]
  -- Size of the quotient cofactor.
  let X₀ := C * exp (T N - T (ρ r + 1) + 2 * lam)
  have entry (u i' : Fin (m + 1)) : |(B i u i' : ℝ)| ≤ X₀ := by
    simp only [B, of_apply, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_pow, Nat.abs_cast]
    have hc' : |((c (r.succAbove u) (i.succAbove i') : ℤ) : ℝ)| ≤ C := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact hc _ _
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
  have detB := StableI.Face.abs_det_le (B i) entry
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
  have cne : (c r i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr coefNe
  have βne (j : Fin (m + 2)) (e : ℕ) : β j ^ e ≠ 0 := (pow_pos (hβ j) e).ne'
  have Bne : ((B i).det).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hBi
  have ti : t i ≠ 0 := by
    intro z
    have := congrArg Int.natAbs z
    rw [tform] at this
    exact (mul_ne_zero (mul_ne_zero cne (βne i _)) (mul_ne_zero (Qpos i).ne' Bne))
      (by simpa using this)
  have vti : (t i).natAbs.factorization ℓ =
      (c r i).natAbs.factorization ℓ + k r i * α i + (Q i).factorization ℓ +
        ((B i).det).natAbs.factorization ℓ := by
    rw [tform, Nat.factorization_mul (mul_ne_zero cne (βne i _))
      (mul_ne_zero (Qpos i).ne' Bne), Nat.factorization_mul cne (βne i _),
      Nat.factorization_mul (Qpos i).ne' Bne, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, α]
    ring
  -- The valuation inequality for every other column.
  have key (j : Fin (m + 2)) (hjk : j ∈ kept) (hj : j ≠ i) :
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
    have vc := StableI.Face.factorization_mul_log_le coefNe ℓ hℓ.one_lt
    have cC : log |((c r i : ℤ) : ℝ)| ≤ log C := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero cne) (hc r i)
    have vN := StableI.Face.factorization_mul_log_le hBi ℓ hℓ.one_lt
    -- Dominance of the lowest gap.
    have prod : (T (ρ r + 1) - T (ρ r)) * Δ ≤ (T (ρ (r.succAbove r')) - T (ρ r)) * (w i ℓ - w j ℓ) :=
      mul_le_mul (by linarith) (gap j hjk hj) pΔ (by linarith)
    have hH := hier (ρ r) rN
    have hKℓ := hK ℓ hℓP
    have cast_si : ((Q i).factorization ℓ : ℝ) + κ i * α i = Kt := by exact_mod_cast si
    have cast_sj : ((Q j).factorization ℓ : ℝ) + κ j * α j = Kt := by exact_mod_cast sj
    rw [e₀] at cast_si
    push_cast
    nlinarith
  refine StableI.Face.sum_ne_zero_of_dominant t i hℓ ti fun j hj => ?_
  by_cases hjk : j ∈ kept
  swap
  · rw [show t j = 0 from dropped j hjk, Int.natAbs_zero]
    exact dvd_zero _
  rw [tform j]
  refine dvd_trans (pow_dvd_pow ℓ (key j hjk hj)) ?_
  have h₁ : ℓ ^ (k r j * α j) ∣ β j ^ k r j := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _)

end CandidateI.Printed
