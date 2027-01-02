import CandidateI.Thin.FinalSeries
import CandidateI.Thin.ArithCountAt
import CandidateI.Thin.ArithBoxV
import CandidateI.Thin.ArithPsi

/-!
# Theorem `thin` of Article I: the first count of Lemma `shortmultiple`

Article I, `papers/I/thin.tex`, proof of Lemma `thintransfer`, first condition of Lemma
`shortmultiple` ("as in the construction step of the proof of Lemma `transfer`"). `countShape`
proves `CountShape` with

`C = c_α + 1`, `Q = a_α^H Q_τ^{2d}`, `b = ⌊e^{(C+2)H}⌋`, `K₃ = C + 2 + log(2K_b + 1)`,
`δ = 1/(2d)`, and the bound `X = (M + 1) e^{ℓ(R₀)} e^{(C+2)H}` for the houses of the coefficients
of `Ψ(P) - R₀ V`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

/-! ### Total degrees -/

section Degree
variable {E : Type} [Field E] {s r d : ℕ}

theorem linear_degree (i : Fin s ⊕ Fin r) (t : E) :
    (MvPolynomial.X i - MvPolynomial.C t : MvPolynomial (Fin s ⊕ Fin r) E).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X i).le

theorem mprod_degree {ι : Type} (m : Multiset ι) (F : ι → MvPolynomial (Fin s ⊕ Fin r) E)
    (h : ∀ i, (F i).totalDegree ≤ 1) : (m.map F).prod.totalDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [h i])

theorem transMono_degree (τy : Fin s → E) (τf : Fin r → E) (ν : Sym (Option (Fin s)) d)
    (μ : Expo r d) : (transMono τy τf ν μ).totalDegree ≤ 2 * d := by
  have h1 : (((ν : Multiset (Option (Fin s))).filterMap id).map fun σ =>
      (MvPolynomial.X (Sum.inl σ) - MvPolynomial.C (τy σ) :
        MvPolynomial (Fin s ⊕ Fin r) E)).prod.totalDegree ≤ d :=
    (mprod_degree _ _ fun σ => linear_degree _ _).trans
      ((card_filterMap_le _ _).trans_eq ν.2)
  have h2 : (∏ ρ, (MvPolynomial.X (Sum.inr ρ) - MvPolynomial.C (τf ρ) :
      MvPolynomial (Fin s ⊕ Fin r) E) ^ (μ.1 ρ : ℕ)).totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum fun ρ _ => ?_).trans μ.2
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact (Nat.mul_le_mul_left _ (linear_degree _ _)).trans_eq (mul_one _)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith)

theorem psi_degree (Q : ℕ) (α : E) (τy : Fin s → E) (τf : Fin r → E) {N : ℕ} (j : Fin N → ℕ)
    (ν : Fin N → Sym (Option (Fin s)) d) (μ : Fin N → Expo r d) (v : Fin N → ℤ) :
    (psiMap Q α τy τf j ν μ v).totalDegree ≤ 2 * d := by
  change (∑ i, MvPolynomial.C ((Q : E) * (v i : E) * α ^ j i) *
    transMono τy τf (ν i) (μ i)).totalDegree ≤ 2 * d
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact transMono_degree _ _ _ _

end Degree

/-! ### The coefficients of `R₀ V` -/

section Cofactor
variable {E : Type} [Field E] [NumberField E] {J : Type} [Fintype J]

omit [Fintype J] in
theorem l1_le_card (f : MvPolynomial J E) {X : ℝ} {n : ℕ} (hn : f.support.card ≤ n) (hX : 0 ≤ X)
    (h : ∀ m, house (f.coeff m) ≤ X) : l1 f ≤ n * X := by
  unfold l1
  refine (sum_le_card_nsmul _ _ X fun m _ => h m).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hX

theorem l1_map (R₀ : MvPolynomial J (𝓞 E)) {u : ℕ} (hu : R₀.totalDegree ≤ u) :
    l1 (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) ≤
      ((Fintype.card J + u).choose u : ℕ) * Real.exp (ell R₀) := by
  refine l1_le_card _ ?_ (Real.exp_pos _).le fun m => ?_
  · refine (card_le_card (MvPolynomial.support_map_subset _ _)).trans
      (card_monomials_le u _ fun m hm => ?_)
    exact (MvPolynomial.le_totalDegree hm).trans hu
  · rw [MvPolynomial.coeff_map]
    exact house_le_ell R₀ m

omit [NumberField E] [Fintype J] in
theorem intC_map (R₀ : MvPolynomial J (𝓞 E)) :
    IntC (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact RingOfIntegers.isIntegral_coe _

end Cofactor

/-! ### The scale -/

/-- `A (H+1) exp(ρ (log H)²) ≤ exp(H)` for large `H`. -/
theorem poly_exp (A ρ : ℝ) : ∀ᶠ H : ℝ in atTop,
    A * (H + 1) * Real.exp (ρ * Real.log H ^ 2) ≤ Real.exp H := by
  have small := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 / (4 * (|ρ| + 1)) by positivity)
  have small' := (Real.isLittleO_log_id_atTop).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [small, small', eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * (|A| + 1))] with H h1 h2 h3 h4
  have H0 : 0 < H := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos H0, abs_of_nonneg (sq_nonneg (Real.log H))] at h1
  simp only [id, Real.norm_eq_abs, abs_of_pos H0] at h2
  have e1 : ρ * Real.log H ^ 2 ≤ H / 4 := by
    calc ρ * Real.log H ^ 2 ≤ (|ρ| + 1) * Real.log H ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self ρ]) (sq_nonneg _)
      _ ≤ (|ρ| + 1) * (1 / (4 * (|ρ| + 1)) * H) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = H / 4 := by field_simp
  have e2 : A * (H + 1) ≤ Real.exp (Real.log H + Real.log H) := by
    rw [Real.exp_add, Real.exp_log H0]
    have : A * (H + 1) ≤ (|A| + 1) * (2 * H) :=
      mul_le_mul (by linarith [le_abs_self A]) (by linarith) (by linarith) (by positivity)
    nlinarith
  calc A * (H + 1) * Real.exp (ρ * Real.log H ^ 2)
      ≤ Real.exp (Real.log H + Real.log H) * Real.exp (H / 4) :=
        mul_le_mul e2 (Real.exp_le_exp.mpr e1) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (Real.log H + Real.log H + H / 4) := (Real.exp_add _ _).symm
    _ ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log H)])

/-! ### The two parts of the coefficients -/

section Parts
variable {E : Type} [Field E] [NumberField E] {a r d : ℕ}

theorem columns_card {H N : ℕ} {Ef : Finset ℕ} (hEf : ∀ j ∈ Ef, (j : ℝ) ≤ H)
    (sel : Fin N → (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d))
    (hsel : Function.Injective (fun i => ((sel i).1, (sel i).2.2))) :
    (N : ℝ) ≤ ((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Expo r d) : ℕ) : ℝ) *
      (H + 1) := by
  have h1 := Fintype.card_le_of_injective _ hsel
  have h2 : Ef.card ≤ H + 1 := by
    have : Ef ⊆ range (H + 1) := fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hEf j hj))
    simpa using card_le_card this
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, mul_assoc] at h1
  have h3 : N ≤ Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Expo r d) * (H + 1) := by
    rw [mul_comm _ (H + 1)]
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  exact_mod_cast h3

theorem box_value {N : ℕ} {ρ H : ℝ} (hρ : 0 ≤ ρ)
    (z : Fin N → Fin (⌊Real.exp (ρ * scaleG H)⌋₊ + 1)) (i : Fin N) :
    |((I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG H)⌋₊ z i : ℤ) : ℝ)| ≤
      Real.exp (ρ * Real.log H ^ 2) := by
  have hG : (scaleG H : ℝ) ≤ Real.log H ^ 2 := Nat.floor_le (by positivity)
  have h1 : ((z i : ℕ) : ℝ) ≤ ⌊Real.exp (ρ * scaleG H)⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.mp (z i).2
  have h2 : (⌊Real.exp (ρ * scaleG H)⌋₊ : ℝ) ≤ Real.exp (ρ * scaleG H) :=
    Nat.floor_le (Real.exp_pos _).le
  have h3 : Real.exp (ρ * scaleG H) ≤ Real.exp (ρ * Real.log H ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG hρ)
  change |(((z i : ℕ) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact h1.trans (h2.trans h3)

theorem half_scale (hd : 0 < d) (H : ℝ) : 1 / (2 * (d : ℝ)) * H * (2 * d : ℕ) = H := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  field_simp

/-- The part `Ψ(P)`. -/
theorem psi_part (hd : 0 < d) {αE : E} {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * αE))
    {H N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hexp : ((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Expo r d) : ℕ) : ℝ) * 4 ^ d *
      (H + 1) * Real.exp (ρ * Real.log H ^ 2) ≤ Real.exp H)
    {τy : Fin a → E} {τf : Fin r → E} {Qt : ℕ} (hQt : 0 < Qt)
    (hQtl : Real.log Qt ≤ 1 / (2 * (d : ℝ)) * H)
    (hy : ∀ σ, IsIntegral ℤ ((Qt : E) * τy σ) ∧
      house ((Qt : E) * τy σ) ≤ Real.exp (1 / (2 * (d : ℝ)) * H))
    (hf : ∀ σ, IsIntegral ℤ ((Qt : E) * τf σ) ∧
      house ((Qt : E) * τf σ) ≤ Real.exp (1 / (2 * (d : ℝ)) * H))
    {Ef : Finset ℕ} (hEf : ∀ j ∈ Ef, (j : ℝ) ≤ H)
    (sel : Fin N → (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d))
    (hsel : Function.Injective (fun i => ((sel i).1, (sel i).2.2)))
    (z : Fin N → Fin (⌊Real.exp (ρ * scaleG (H : ℝ))⌋₊ + 1)) :
    IntC (psiMap (aα ^ H * Qt ^ (2 * d)) αE τy τf (fun i => ((sel i).1.1 : ℕ))
      (fun i => (sel i).1.2) (fun i => (sel i).2.2)
      (I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG (H : ℝ))⌋₊ z)) ∧
    l1 (psiMap (aα ^ H * Qt ^ (2 * d)) αE τy τf (fun i => ((sel i).1.1 : ℕ))
      (fun i => (sel i).1.2) (fun i => (sel i).2.2)
      (I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG (H : ℝ))⌋₊ z)) ≤
        Real.exp ((calpha aα αE + 2) * H) := by
  have hN := columns_card hEf sel hsel
  obtain ⟨c₃, ec₃⟩ : ∃ c₃ : ℕ, c₃ = Fintype.card (Sym (Option (Fin a)) d) *
    Fintype.card (Expo r d) := ⟨_, rfl⟩
  rw [← ec₃] at hN hexp
  obtain ⟨A, eA⟩ : ∃ A : ℝ, A = 2 * Real.exp (1 / (2 * (d : ℝ)) * H) := ⟨_, rfl⟩
  have hQtA : (Qt : ℝ) ≤ Real.exp (1 / (2 * (d : ℝ)) * H) := by
    rw [← Real.exp_log (show (0 : ℝ) < Qt by exact_mod_cast hQt)]
    exact Real.exp_le_exp.mpr hQtl
  have e1 : 1 ≤ Real.exp (1 / (2 * (d : ℝ)) * H) := Real.one_le_exp (by positivity)
  obtain ⟨psiI, psiL⟩ := psi_bound αE haα hint τy τf (A := A) (by linarith) (fun σ => (hy σ).1)
    (fun σ => (hf σ).1) (fun σ => by linarith [(hy σ).2]) (fun σ => by linarith [(hf σ).2])
    (by linarith) (H := H) (fun i => ((sel i).1.1 : ℕ))
    (fun i => by exact_mod_cast hEf _ (sel i).1.1.2) (fun i => (sel i).1.2) (fun i => (sel i).2.2)
    (I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG (H : ℝ))⌋₊ z) (box_value hρ z)
  refine ⟨psiI, psiL.trans ?_⟩
  have hA : A ^ (2 * d) = 4 ^ d * Real.exp H := by
    rw [eA, mul_pow, pow_mul, ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · rw [mul_comm, half_scale hd]
  rw [hA]
  have h1 := mul_le_mul_of_nonneg_right hN (show 0 ≤ Real.exp (calpha aα αE * H) *
    Real.exp (ρ * Real.log H ^ 2) * (4 ^ d * Real.exp H) by positivity)
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right hexp
    (show 0 ≤ Real.exp (calpha aα αE * H) * Real.exp H by positivity)
  calc _ = c₃ * 4 ^ d * (H + 1) * Real.exp (ρ * Real.log H ^ 2) *
        (Real.exp (calpha aα αE * H) * Real.exp H) := by ring
    _ ≤ _ := h2
    _ = Real.exp ((calpha aα αE + 2) * H) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- The part `R₀ V`. -/
theorem cof_part {J : Type} [Fintype J] {R₀ : MvPolynomial J (𝓞 E)} {u D Dmax : ℕ}
    (hu : R₀.totalDegree ≤ u) (hD : D ≤ Dmax) {V : MvPolynomial J E} {Y : ℝ} (hY : 0 ≤ Y)
    (coefV : ∀ m, IsIntegral ℤ (V.coeff m) ∧ house (V.coeff m) ≤ Y)
    (supV : V.support.card ≤ (Fintype.card J + D).choose D) :
    IntC (MvPolynomial.map (algebraMap (𝓞 E) E) R₀ * V) ∧
      l1 (MvPolynomial.map (algebraMap (𝓞 E) E) R₀ * V) ≤
        ((Fintype.card J + u).choose u : ℕ) * Real.exp (ell R₀) *
          (((Fintype.card J + Dmax).choose Dmax : ℕ) * Y) := by
  refine ⟨IntC_mul (intC_map R₀) fun m => (coefV m).1, (l1_mul _ _).trans ?_⟩
  refine mul_le_mul (l1_map R₀ hu) (l1_le_card _ (supV.trans ?_) hY fun m => (coefV m).2)
    (l1_nonneg _) (by positivity)
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (by omega)

end Parts

/-- The size of `X = (M+1) e^{ℓ} e^{(C+2)H}`. -/
theorem size_X {c M ℓ T ε H : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ) (hT : 0 ≤ T)
    (hH : Real.log (2 * c * (M + 1) + 1) ≤ ε * H) :
    Real.log (2 * c * ((M + 1) * Real.exp ℓ * Real.exp T) + 1) ≤ T + (ℓ + ε * H) := by
  have h1 : 1 ≤ Real.exp ℓ * Real.exp T :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hℓ) (Real.one_le_exp hT)
  have h2 : 2 * c * ((M + 1) * Real.exp ℓ * Real.exp T) + 1 ≤
      (2 * c * (M + 1) + 1) * (Real.exp ℓ * Real.exp T) := by
    calc _ = 2 * c * (M + 1) * (Real.exp ℓ * Real.exp T) + 1 := by ring
      _ ≤ 2 * c * (M + 1) * (Real.exp ℓ * Real.exp T) + Real.exp ℓ * Real.exp T := by linarith
      _ = _ := by ring
  have p : 0 < 2 * c * (M + 1) + 1 := by positivity
  refine (Real.log_le_log (by positivity) h2).trans ?_
  rw [Real.log_mul p.ne' (by positivity), ← Real.exp_add, Real.log_exp]
  linarith

/-! ### The count -/

/-- **`CountShape`**, for every list and every point. -/
theorem countShape {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) (α : K) : CountShape hs B α := by
  intro E _ αE aα _ haα hint
  obtain ⟨c, hc0, final⟩ := countAt_of_house E
  have cα0 := calpha_nonneg αE haα
  obtain ⟨C, eC⟩ : ∃ C : ℝ, C = calpha aα αE + 1 := ⟨_, rfl⟩
  have hC : 0 ≤ C := by linarith
  refine ⟨C, hC, ?_⟩
  intro F _ _ φ _ _ d u hd hu ρ hρ
  obtain ⟨Kb, hKb, boxes⟩ := box_exists E (resE φ E) (valXi hs B φ α) (2 * d)
  refine ⟨C + 2 + Real.log (2 * Kb + 1), add_nonneg (by linarith) (Real.log_nonneg (by linarith)),
    fun ε hε => ⟨1 / (2 * (d : ℝ)), by positivity, ?_⟩⟩
  obtain ⟨n₁, en₁⟩ : ∃ n₁ : ℕ, n₁ = (Fintype.card (Fin a ⊕ Fin r) + u).choose u := ⟨_, rfl⟩
  obtain ⟨n₂, en₂⟩ : ∃ n₂ : ℕ, n₂ = (Fintype.card (Fin a ⊕ Fin r) + 2 * d).choose (2 * d) :=
    ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = n₁ * (n₂ * Kb) := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [eM]
    positivity
  have big := tendsto_natCast_atTop_atTop.eventually ((poly_exp
    (((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Expo r d) : ℕ) : ℝ) * 4 ^ d) ρ).and
    ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop (Real.log (2 * c * (M + 1) + 1) / ε))))
  filter_upwards [big] with H ⟨hexp, H1, hHε⟩
  intro τy τf Qt hQt hQtl hy hf
  refine final hs B φ α αE d u C ρ ε _ H τy τf
    ⟨aα ^ H * Qt ^ (2 * d), Nat.mul_pos (pow_pos haα _) (pow_pos hQt _), ?_, ?_⟩
  · have p1 : ((aα : ℝ) ^ H) ≠ 0 := (pow_pos (by exact_mod_cast haα) _).ne'
    have p2 : ((Qt : ℝ) ^ (2 * d)) ≠ 0 := (pow_pos (by exact_mod_cast hQt) _).ne'
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul p1 p2, Real.log_pow, Real.log_pow]
    have h1 : Real.log aα ≤ calpha aα αE := le_add_of_nonneg_right (le_max_left _ _)
    have h2 : ((2 * d : ℕ) : ℝ) * Real.log Qt ≤ H := by
      calc ((2 * d : ℕ) : ℝ) * Real.log Qt ≤ ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ)) * H) :=
            mul_le_mul_of_nonneg_left hQtl (Nat.cast_nonneg _)
        _ = H := by rw [mul_comm, half_scale hd]
    rw [eC]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) H)]
  intro R₀ hdeg hdegu
  obtain ⟨D, eD⟩ : ∃ D : ℕ, D = 2 * d - R₀.totalDegree := ⟨_, rfl⟩
  have hDd : D + R₀.totalDegree = 2 * d := by omega
  obtain ⟨b, eb⟩ : ∃ b : ℕ, b = ⌊Real.exp ((C + 2) * H)⌋₊ := ⟨_, rfl⟩
  have hb1 : (b : ℝ) ≤ Real.exp ((C + 2) * H) := eb ▸ Nat.floor_le (Real.exp_pos _).le
  have hb2 : Real.exp ((C + 2) * H) ≤ b + 1 := eb ▸ (Nat.lt_floor_add_one _).le
  obtain ⟨V, inj, val, degV, coefV, supV⟩ := boxes D (by omega) b
  refine ⟨_, b, V, Kb * b, (M + 1) * Real.exp (ell R₀) * Real.exp ((C + 2) * H), inj, val, ?_, ?_,
    ?_, by positivity, ?_, ?_⟩
  · have h1 : 2 * (Kb * b) ≤ (2 * Kb + 1) * Real.exp ((C + 2) * H) := by
      have := mul_le_mul_of_nonneg_left hb1 hKb
      nlinarith [Real.exp_pos ((C + 2) * H)]
    refine h1.trans ?_
    have p : 0 < 2 * Kb + 1 := by linarith
    rw [add_mul (C + 2), Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc 2 * Kb + 1 = Real.exp (Real.log (2 * Kb + 1)) := (Real.exp_log p).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) H1)
  · have h : (Fintype.card (Fin a ⊕ Fin r) + D).choose D =
        (a + r + 2 * d - R₀.totalDegree).choose (a + r) := by
      rw [← Nat.choose_symm_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      congr 1
      omega
    rw [h, Nat.cast_mul]
  · rw [Real.le_log_iff_exp_le (by positivity)]
    exact hb2
  · refine size_X hc0 hM (ell_nonneg R₀) (by positivity) ?_
    rw [div_le_iff₀ hε] at hHε
    linarith
  intro Ef hEf N sel hsel f hfm
  obtain ⟨z, -, rfl⟩ := mem_image.mp hfm
  obtain ⟨psiI, psiX⟩ := psi_part hd haα hint hρ.le hexp hQt hQtl hy hf hEf sel hsel z.1
  obtain ⟨cofI, cofX⟩ := cof_part hdegu (show D ≤ 2 * d by omega) (by positivity) (coefV z.2)
    (supV z.2)
  rw [← en₁, ← en₂] at cofX
  constructor
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (psi_degree _ _ _ _ _ _ _ _) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.map (algebraMap (𝓞 E) E) R₀).totalDegree ≤ R₀.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have h2 := degV z.2
    omega
  · intro mm
    refine ⟨IntC_sub psiI cofI mm, ?_⟩
    refine (house_coeff_le_l1 _ mm).trans ((l1_sub _ _).trans ?_)
    have h1 : Real.exp ((C + 2) * H) ≤ Real.exp (ell R₀) * Real.exp ((C + 2) * H) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (ell_nonneg R₀))
    have h2 : Real.exp ((calpha aα αE + 2) * H) ≤ Real.exp ((C + 2) * H) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have h3 : (n₁ : ℝ) * Real.exp (ell R₀) * (n₂ * (Kb * b)) ≤
        M * (Real.exp (ell R₀) * Real.exp ((C + 2) * H)) := by
      calc (n₁ : ℝ) * Real.exp (ell R₀) * (n₂ * (Kb * b)) =
            M * (Real.exp (ell R₀) * b) := by rw [eM]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ Real.exp ((calpha aα αE + 2) * H) + n₁ * Real.exp (ell R₀) * (n₂ * (Kb * b)) :=
          add_le_add psiX cofX
      _ ≤ Real.exp (ell R₀) * Real.exp ((C + 2) * H) +
          M * (Real.exp (ell R₀) * Real.exp ((C + 2) * H)) := add_le_add (h2.trans h1) h3
      _ = _ := by ring

end
end CandidateI.Thin.Final
