import AppendixA.Compare.Image

/-!
# Run 167 · Lemma A.2: choice of the component and assembly (mult.tex 161–167)

`exists_comp_notMem`: for `R` with `ν(R) = μ(V)`, the polynomial `d(s)^m R(s, num/d)`
does not vanish on some component `U` of `u⁻¹V`. Otherwise it lies in the radical ideal
`J = u^*(I(V))`, whose elements have order `≥ q μ(V)` along `β`, while its own order is `μ(V)`.
For that `U`, `R ∉ I(W)`, so `W ≠ V`.

`compare_of_dim`: Lemma A.2 for the data of Theorem A.1, given `dim U ≤ dim W` for the
components (the finiteness step of mult.tex 129–136, proved in `A167.Finite`).
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

variable {E : Type u} [Field E] {t : ℕ}

theorem exists_comp_notMem [IsAlgClosed E] {q : ℕ} (hq2 : 2 ≤ q) (hq : (q : E) ≠ 0)
    {y : Fin t → PowerSeries E}
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} [V.IsPrime] (hV0 : V ≠ ⊥)
    (hμ : 1 < mu (arcOf y) V) {d : Polynomial E} (hd0 : d.coeff 0 ≠ 0)
    (num : Fin t → MvPolynomial (Option (Fin t)) E)
    (hynum : ∀ j, aeval (arcS q (by omega) y) (num j) = (d : PowerSeries E) * y j)
    {R : MvPolynomial (Option (Fin t)) E} (hRμ : nu (arcOf y) R = mu (arcOf y) V) :
    ∃ U ∈ (Ideal.map (pw q) V).minimalPrimes, liftQ d num R.totalDegree R ∉ U := by
  have hq0 : 0 < q := by omega
  have hx : X none ∉ V := by simpa using sub_notMem_of_mu hμ 0
  by_contra hall
  push Not at hall
  set J := Ideal.map (pw q) V with hJdef
  have hrad : J.radical = J :=
    le_antisymm (by rw [hJdef, ← ker_eq q V hq0]; exact isRadical_ker q V hq hx) Ideal.le_radical
  have hJ : liftQ d num R.totalDegree R ∈ J := by
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.mpr fun U hU => hall U hU
  set μ0 := (mu (arcOf y) V).toNat with hμ0
  have hμfin : ((μ0 : ℕ) : ℕ∞) = mu (arcOf y) V := ENat.natCast_toNat (mu_ne_top hy hV0)
  have hle : J ≤ (Ideal.span {PowerSeries.X ^ (q * μ0)}).comap (aeval (arcS q (by omega) y)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, Ideal.mem_comap, aeval_arcS_pw, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
    intro i hi
    apply PowerSeries.coeff_of_lt_order
    rw [PowerSeries.order_expand]
    have h1 : (μ0 : ℕ∞) ≤ (aeval (arcOf y) F).order := hμfin ▸ mu_le_nu (arcOf y) hF
    calc (i : ℕ∞) < ((q * μ0 : ℕ) : ℕ∞) := by exact_mod_cast hi
      _ = q • (μ0 : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; rfl
      _ ≤ q • (aeval (arcOf y) F).order := nsmul_le_nsmul_right h1 q
  have h2 := hle hJ
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, liftQ_arc d num _ y hynum le_rfl] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 := congrArg PowerSeries.order hc
  rw [PowerSeries.order_mul, PowerSeries.order_pow, order_coe_d hd0, smul_zero, zero_add,
    PowerSeries.order_mul, PowerSeries.order_X_pow] at h3
  have h4 : ((q * μ0 : ℕ) : ℕ∞) ≤ (μ0 : ℕ∞) := by
    rw [hμfin, ← hRμ]
    show _ ≤ (aeval (arcOf y) R).order
    rw [h3]; exact le_self_add
  have h5 : q * μ0 ≤ μ0 := by exact_mod_cast h4
  have h6 : 1 < μ0 := by
    have : ((1 : ℕ) : ℕ∞) < (μ0 : ℕ∞) := by rw [hμfin]; exact_mod_cast hμ
    exact_mod_cast this
  nlinarith

/-- Lemma A.2 for the data of Theorem A.1, given `dim U ≤ dim W` on the components. -/
theorem compare_of_dim [IsAlgClosed E] {q Δ : ℕ} (hq2 : 2 ≤ q) (hq : (q : E) ≠ 0)
    (hΔ : 1 ≤ Δ) {y : Fin t → PowerSeries E}
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    {d : Polynomial E} (hd0 : d.coeff 0 ≠ 0) (hdΔ : d.natDegree + 1 ≤ Δ)
    (num : Fin t → MvPolynomial (Option (Fin t)) E) (hnum : ∀ j, (num j).totalDegree ≤ Δ)
    (hynum : ∀ j, aeval (arcS q (by omega) y) (num j) = (d : PowerSeries E) * y j)
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} [V.IsPrime] (hV0 : V ≠ ⊥)
    (hμ : 1 < mu (arcOf y) V)
    (hdim : ∀ U ∈ (Ideal.map (pw q) V).minimalPrimes, ∀ [U.IsPrime],
      dimN U ≤ dimN (Wc U d num)) :
    ∃ W : Ideal (MvPolynomial (Option (Fin t)) E), W.IsPrime ∧ W ≠ V ∧
      dim W = dim V ∧ deg W ≤ (A152.Lc (t + 1) q Δ : ℚ) * deg V ∧
      mu (arcOf y) V ≤ mu (arcOf y) W := by
  have hq0 : 0 < q := by omega
  have hx : X none ∉ V := by simpa using sub_notMem_of_mu hμ 0
  have hd : d ≠ 0 := fun h => hd0 (by rw [h, Polynomial.coeff_zero])
  obtain ⟨R, hRV, hRμ⟩ := mu_attained (arcOf y) V
  obtain ⟨U, hU, hRU⟩ := exists_comp_notMem hq2 hq hy hV0 hμ hd0 num hynum hRμ
  have hUp : U.IsPrime := hU.1.1
  have hD := dS_notMem hq0 hq hμ hU hd
  obtain ⟨-, -, -, hdUV, hdegU⟩ := comp_props hq0 hq hx hU
  have hcmp := compare_scaled (Wc_isPrime U d num) hUp (c := 1) (e := Δ) le_rfl hΔ
    (fun m => by rw [one_mul]; exact hilb_W_le U d num hnum hdΔ hD m)
  have hdW : dimN (Wc U d num) = dimN U := le_antisymm hcmp.1 (hdim U hU)
  refine ⟨Wc U d num, Wc_isPrime U d num, ?_, ?_, ?_, mu_le_mu_W hq0 hq hμ hU hd0 num hynum⟩
  · intro hWV
    apply hRU
    rw [← ι_eq_zero U, liftQ_ι U d num hD le_rfl]
    have : R ∈ Wc U d num := hWV ▸ hRV
    rw [(RingHom.mem_ker).mp this, mul_zero]
  · rw [dim_eq_dimN (Wc_isPrime U d num), dim_eq_dimN ‹V.IsPrime›, hdW, hdUV]
  · have h1 := hcmp.2 hdW
    have hdV : dimN V ≤ t + 1 := by
      have := dimN_le (σ := Option (Fin t)) (C := E) ‹V.IsPrime›
      simpa using this
    have hpow : (Δ : ℚ) ^ dimN U ≤ (Δ : ℚ) ^ (t + 1) := by
      rw [hdUV]
      exact pow_le_pow_right₀ (by exact_mod_cast hΔ) hdV
    have hdV0 : (0 : ℚ) ≤ deg V := (deg_pos (‹V.IsPrime›.ne_top)).le
    have hdU0 : (0 : ℚ) ≤ deg U := (deg_pos hUp.ne_top).le
    calc deg (Wc U d num) ≤ (1 : ℕ) * (Δ : ℚ) ^ dimN U * deg U := by exact_mod_cast h1
      _ ≤ (Δ : ℚ) ^ (t + 1) * (q * deg V) := by
          rw [Nat.cast_one, one_mul]
          exact mul_le_mul hpow hdegU hdU0 (by positivity)
      _ = (A152.Lc (t + 1) q Δ : ℚ) * deg V := by simp only [A152.Lc]; push_cast; ring

end A167
