import ArticleOne.I4ContactoShort

/-!
# The counting step of Lemma `thintransfer` (Article I-R9)

Printed (thin.tex, proof of Lemma `thintransfer`, "The auxiliary polynomial"): Lemma
`shortmultiple` in degree `2d`, with `R_d` prescribed monomials, coefficient bound `e^{ρG}`,
`B' = (C+2)H`, and `ℓ(R_0) + o_{d,J}(H)` added to `B'` in its first condition. The second
condition is checked by comparing `ρ G R_d ≥ ρ c_1 H d^{t-r/k}` (Proposition `thinrank`) with
`e (C+2) H (binom(t+2d,t) - binom(t+2d-u',t)) ≤ e (C+2) u (3d)^{t-1} H` (a quarter, by the choice
of `d`), `e binom(t+2d,t) ℓ(R_0)` (an eighth, by `K_d` and `H ≥ K_d ℓ(R_0)`) and
`e binom(t+2d,t) o(H)` (an eighth, for `H ≥ H_0`).

`count_margin` is that comparison, with `X = d^{t-r/k}`, `U = u (3d)^{t-1}`,
`Dtop = binom(t+2d,t)`, `Dlow = binom(t+2d-u',t)`, `o(H) = ε H`; the rank bound of
Proposition `thinrank` enters as the hypothesis `rank : c_1 H X ≤ G R_d`.
`count_step` feeds it into the stable `I4Contacto.shortMultiple` (Lemma `shortmultiple`): the
first condition (the count of the values `Ψ(P) - R_0 V`) is the hypothesis `first`, in the
printed form `log #{Ψ(P) - R_0 V} ≤ e (B' + η) binom(t+2d,t)` with `η = ℓ(R_0) + ε H`.
-/

set_option autoImplicit false
open Real Finset
open scoped Classical

namespace CandidateI.Thin.Arith

/-- **The second condition of Lemma `shortmultiple` in Lemma `thintransfer`**:
`e (B' + ℓ + ε H) D_{2d} < R_d ρ G + e D_{2d-u'} B'` with `B' = (C+2) H`. -/
theorem count_margin {e C H G ρ c₁ X U Dtop Dlow ℓ ε Kd Rd : ℝ}
    (he : 0 ≤ e) (hC : 0 ≤ C + 2) (hH : 0 < H) (hρ : 0 ≤ ρ) (pos : 0 < ρ * c₁ * X)
    (rank : c₁ * H * X ≤ G * Rd)
    (choice : 4 * e * (C + 2) * U ≤ ρ * c₁ * X)
    (conds : Dtop - Dlow ≤ U)
    (hKd : Kd = 8 * e * Dtop / (ρ * c₁ * X)) (scale : Kd * ℓ ≤ H)
    (err : 8 * e * Dtop * ε ≤ ρ * c₁ * X) :
    e * ((C + 2) * H + (ℓ + ε * H)) * Dtop < Rd * (ρ * G) + e * Dlow * ((C + 2) * H) := by
  have a1 : e * (C + 2) * H * (Dtop - Dlow) ≤ e * (C + 2) * H * U :=
    mul_le_mul_of_nonneg_left conds (mul_nonneg (mul_nonneg he hC) hH.le)
  have a2 := mul_le_mul_of_nonneg_right choice hH.le
  have a3 : 8 * e * Dtop * ℓ ≤ H * (ρ * c₁ * X) := by
    rw [hKd, div_mul_eq_mul_div, div_le_iff₀ pos] at scale
    exact scale
  have a4 := mul_le_mul_of_nonneg_right err hH.le
  have a5 := mul_le_mul_of_nonneg_left rank hρ
  have a6 : 0 < ρ * c₁ * X * H := mul_pos pos hH
  linarith

/-- `x ≤ log (⌊e^x⌋ + 1)` and `⌊e^x⌋ ≤ e^x`: the box `[0, ⌊e^{ρG}⌋]` of the printed coefficients. -/
theorem floor_exp (x : ℝ) :
    x ≤ Real.log ((⌊exp x⌋₊ : ℝ) + 1) ∧ (⌊exp x⌋₊ : ℝ) ≤ exp x := by
  refine ⟨?_, Nat.floor_le (exp_pos x).le⟩
  have h := Nat.lt_floor_add_one (exp x)
  calc x = Real.log (exp x) := (Real.log_exp x).symm
    _ ≤ _ := Real.log_le_log (exp_pos x) h.le

/-- **The counting step of Lemma `thintransfer`**: with the rank bound of Proposition
`thinrank` and the printed first condition, Lemma `shortmultiple` (stable
`I4Contacto.shortMultiple`) gives a nonzero integer vector `v` (the coefficients of `P` on the
`R_d` chosen monomials) with `|v_i| ≤ a` and `R_0 ∣ Ψ(v)`. -/
theorem count_step {T : Type*} [CommRing T] [IsDomain T] {N m a b : ℕ} (R : T) (nz : R ≠ 0)
    (ψ : (Fin N → ℤ) →+ T) (V : (Fin m → Fin (b + 1)) → T) (inj : Function.Injective V)
    {e C H G ρ c₁ X U Dtop Dlow ℓ ε Kd : ℝ}
    (hm : (m : ℝ) = e * Dlow)
    (la : ρ * G ≤ Real.log (a + 1 : ℝ)) (lb : (C + 2) * H ≤ Real.log (b + 1 : ℝ))
    (first : Real.log ((univ.image (fun z : (Fin N → Fin (a + 1)) × (Fin m → Fin (b + 1)) =>
      ψ (I4Contacto.boxVec N a z.1) - R * V z.2)).card : ℝ) ≤
        e * ((C + 2) * H + (ℓ + ε * H)) * Dtop)
    (he : 0 ≤ e) (hC : 0 ≤ C + 2) (hH : 0 < H) (hρ : 0 ≤ ρ) (pos : 0 < ρ * c₁ * X)
    (rank : c₁ * H * X ≤ G * N)
    (choice : 4 * e * (C + 2) * U ≤ ρ * c₁ * X)
    (conds : Dtop - Dlow ≤ U)
    (hKd : Kd = 8 * e * Dtop / (ρ * c₁ * X)) (scale : Kd * ℓ ≤ H)
    (err : 8 * e * Dtop * ε ≤ ρ * c₁ * X) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (a : ℤ)) ∧ R ∣ ψ v := by
  have big : e * ((C + 2) * H + (ℓ + ε * H)) * Dtop < N * (ρ * G) + m * ((C + 2) * H) := by
    rw [hm]
    have := count_margin he hC hH hρ pos rank choice conds hKd scale err
    linarith
  exact I4Contacto.shortMultiple R nz ψ V inj la lb big first

/-- `binom(n, s+1) - binom(n - u', s+1) ≤ u' binom(n-1, s)`. -/
theorem choose_sub_le (n s : ℕ) : ∀ u' : ℕ,
    n.choose (s + 1) ≤ (n - u').choose (s + 1) + u' * (n - 1).choose s
  | 0 => by simp
  | u' + 1 => by
    have ih := choose_sub_le n s u'
    have step : (n - u').choose (s + 1) ≤ (n - (u' + 1)).choose (s + 1) + (n - 1).choose s := by
      rcases Nat.eq_zero_or_pos (n - u') with h | h
      · rw [h, Nat.choose_zero_succ]
        exact Nat.zero_le _
      · obtain ⟨k, hk⟩ : ∃ k, n - u' = k + 1 := ⟨n - u' - 1, by omega⟩
        have hk' : n - (u' + 1) = k := by omega
        have hle := Nat.choose_le_choose s (show k ≤ n - 1 by omega)
        rw [hk, hk', Nat.choose_succ_succ']
        omega
    rw [Nat.succ_mul]
    omega

/-- **The number of conditions** (printed): for `1 ≤ t ≤ d` and `u' ≤ u`,
`binom(t+2d, t) - binom(t+2d-u', t) ≤ u binom(t-1+2d, t-1) ≤ u (3d)^{t-1}`. -/
theorem conditions_le {t d u u' : ℕ} (ht : 1 ≤ t) (htd : t ≤ d) (hu : u' ≤ u) :
    ((t + 2 * d).choose t : ℝ) - ((t + 2 * d - u').choose t : ℝ) ≤
      (u : ℝ) * (3 * d : ℝ) ^ (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h1 := choose_sub_le (s + 1 + 2 * d) s u'
  have h2 : (s + 1 + 2 * d - 1).choose s ≤ (3 * d) ^ s := by
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h3 : u' * (s + 1 + 2 * d - 1).choose s ≤ u * (3 * d) ^ s :=
    Nat.mul_le_mul hu h2
  have h4 : (s + 1 + 2 * d).choose (s + 1) ≤
      (s + 1 + 2 * d - u').choose (s + 1) + u * (3 * d) ^ s := by omega
  have h5 : ((s + 1 + 2 * d).choose (s + 1) : ℝ) ≤
      ((s + 1 + 2 * d - u').choose (s + 1) : ℝ) + (u : ℝ) * (3 * d : ℝ) ^ s := by
    exact_mod_cast h4
  simp only [Nat.add_sub_cancel]
  linarith

/-- **The counting step of Lemma `thintransfer`, with the printed count of conditions**:
`count_step` with `D_{2d} = binom(t+2d, t)`, `D_{2d-u'} = binom(t+2d-u', t)`,
`U = u (3d)^{t-1}` (the hypothesis `conds` discharged by `conditions_le`). The rank bound of
Proposition `thinrank` is the hypothesis `rank : c_1 H d^{t-r/k} ≤ G R_d` (with `X = d^{t-r/k}`),
the choice of `d` is `choice`, the choice of `K_d` is `hKd`. -/
theorem count_step_printed {T : Type*} [CommRing T] [IsDomain T] {N m a b t d u u' : ℕ}
    (R : T) (nz : R ≠ 0)
    (ψ : (Fin N → ℤ) →+ T) (V : (Fin m → Fin (b + 1)) → T) (inj : Function.Injective V)
    {e C H G ρ c₁ X ℓ ε Kd : ℝ}
    (ht : 1 ≤ t) (htd : t ≤ d) (hu : u' ≤ u)
    (hm : (m : ℝ) = e * ((t + 2 * d - u').choose t : ℝ))
    (la : ρ * G ≤ Real.log (a + 1 : ℝ)) (lb : (C + 2) * H ≤ Real.log (b + 1 : ℝ))
    (first : Real.log ((univ.image (fun z : (Fin N → Fin (a + 1)) × (Fin m → Fin (b + 1)) =>
      ψ (I4Contacto.boxVec N a z.1) - R * V z.2)).card : ℝ) ≤
        e * ((C + 2) * H + (ℓ + ε * H)) * ((t + 2 * d).choose t : ℝ))
    (he : 0 ≤ e) (hC : 0 ≤ C + 2) (hH : 0 < H) (hρ : 0 ≤ ρ) (pos : 0 < ρ * c₁ * X)
    (rank : c₁ * H * X ≤ G * N)
    (choice : 4 * e * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (t - 1)) ≤ ρ * c₁ * X)
    (hKd : Kd = 8 * e * ((t + 2 * d).choose t : ℝ) / (ρ * c₁ * X)) (scale : Kd * ℓ ≤ H)
    (err : 8 * e * ((t + 2 * d).choose t : ℝ) * ε ≤ ρ * c₁ * X) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (a : ℤ)) ∧ R ∣ ψ v :=
  count_step R nz ψ V inj hm la lb first he hC hH hρ pos rank choice (conditions_le ht htd hu)
    hKd scale err

end CandidateI.Thin.Arith
