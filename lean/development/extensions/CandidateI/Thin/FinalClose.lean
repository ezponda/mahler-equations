import CandidateI.Thin.FinalShape
import CandidateI.Thin.FinalThin

/-!
# Lemma `thintransfer` of Article I for the adapted list: the order of choices

Article I, `papers/I/thin.tex`, table "Order of choices" (Section `thinplan`) and Lemma
`thintransfer`. The table is realized as the existential witnesses of `TransferBoundHypothesis`:

* List: `q`, `c` (from `RankShape`);
* Point: `E ⊃ E₀`, `a_α`, `C` (from `SeriesShape`), `λ = -log|α|_v`, `ρ`, `η`, `c₁`;
* Degree: `d` (`choose_degree`), `K_d`, `J`, `N`;
* Families: `τ`, `ν`, `κ`, `σ` are universally quantified in `TransferBound`;
* Scale: `H₀`, `C₂`, independent of `R₀`.

`local_transfer` is the assembly at a place with a normalized norm (`LocalNorm`); the rank passes
from `K` to `E` by `rank_descend`. At a finite place `v` of the field of the statement the
normalized norm is the stable layer's `finitePowerAbs`, and the bound is transported to Mathlib's
norm with the constant `[E₁:ℚ] C₂`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

/-! ### The two normalized places -/

theorem localNorm_complex (φ : K →+* ℂ) : LocalNorm φ where
  integral_le E _ x _ := (norm_embedding_le_house x (φ.comp (algebraMap E K))).trans
    (le_max_right _ _)
  nat_lower m hm := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Complex.norm_natCast]
    exact (inv_le_one_of_one_le₀ h1).trans h1
  liou E _ y hy := liouville_embedding y hy (φ.comp (algebraMap E K))

theorem localNorm_finite {E₁ : Type} [Field E₁] [NumberField E₁] (v : FinitePlace E₁)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) : LocalNorm (finitePowerEmbedding v φ) where
  integral_le E _ x hx := ((finitePowerExtension v φ E).finite rfl (x : K)
    (hx.map (IntermediateField.val E))).trans (le_max_left _ _)
  nat_lower m hm := by
    have : NumberField (⊥ : IntermediateField ℚ K) := ⟨⟩
    exact (finitePowerExtension v φ ⊥).integers rfl m hm
  liou E _ y hy := by
    obtain ⟨M, pM, prod, mul⟩ := integralNorm (F := WithAbs (finitePowerAbs v)) (y : E)
      y.isIntegral_coe hy
    have a1 := finiteFactor (finitePowerEmbedding v φ) (y : E) y.isIntegral_coe
      fun a ha => (finitePowerExtension v φ E).finite rfl a ha
    rw [← mul (finitePowerEmbedding v φ)] at a1
    have a2 := (finitePowerExtension v φ E).integers rfl M pM
    let X : ℝ := max 0 (Real.log (house (y : E)))
    have hB : house (y : E) ≤ Real.exp X := by
      rcases (house_nonneg (y : E)).eq_or_lt with h | h
      · rw [← h]
        exact (Real.exp_pos _).le
      · calc house (y : E) = Real.exp (Real.log (house (y : E))) := (Real.exp_log h).symm
          _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
    have a3 := norm_le_pow E prod (Real.one_le_exp (le_max_left _ _)) hB
    have pM' : (0 : ℝ) < M := by exact_mod_cast pM
    rw [Real.exp_neg, Real.exp_nat_mul]
    exact ((inv_le_inv₀ (pow_pos (Real.exp_pos _) _) pM').mpr a3).trans (a2.trans a1)

/-! ### The rank over `E` -/

theorem finrank_map_le {k k' ι J : Type} [Field k] [Field k'] (f : k →+* k') [Fintype J]
    (v : ι → J → k) :
    Module.finrank k' (Submodule.span k' (Set.range fun i => f ∘ v i)) ≤
      Module.finrank k (Submodule.span k (Set.range v)) := by
  obtain ⟨N, sel, hN, li⟩ := select_indep (K := k') (fun i => f ∘ v i)
  have li' : LinearIndependent k (v ∘ sel) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro c hc i
    have h := li (fun i => f (c i)) (by
      funext j
      have e := congrArg f (congrFun hc j)
      simpa [Finset.sum_apply] using e) i
    exact f.injective (h.trans (map_zero f).symm)
  rw [← hN]
  have h1 := finrank_span_eq_card li'
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range sel v))

section Descent
variable (E : IntermediateField ℚ K) {a r d : ℕ}

theorem map_ynu (y : Fin a → E⟦X⟧) (ν : Sym (Option (Fin a)) d) :
    PowerSeries.map (algebraMap E K) (ynu y ν) =
      ynu (fun σ => PowerSeries.map (algebraMap E K) (y σ)) ν := by
  unfold ynu
  rw [map_multiset_prod, Multiset.map_map]
  rfl

theorem map_fmu (f : Fin r → E⟦X⟧) (μ : Expo r d) :
    PowerSeries.map (algebraMap E K) (fmu f μ) =
      fmu (fun ρ => PowerSeries.map (algebraMap E K) (f ρ)) μ := by
  unfold fmu
  rw [map_prod]
  exact prod_congr rfl fun ρ _ => map_pow _ _ _

theorem ob_map {ι : Type} (C : ι → Finset ℕ) (α : E) (f : E⟦X⟧) :
    ob C (α : K) (PowerSeries.map (algebraMap E K) f) = algebraMap E K ∘ ob C α f := by
  funext c
  simp only [ob_apply, Function.comp_apply, map_sum, map_mul, map_pow, PowerSeries.coeff_map]
  rfl

/-- The rank of a family of vectors `J → k`. -/
def famRank {k ι J : Type} [Field k] (v : ι → J → k) : ℕ :=
  Module.finrank k (Submodule.span k (Set.range v))

theorem famRank_le_card {k ι J : Type} [Field k] [Fintype ι] (v : ι → J → k) :
    famRank v ≤ Fintype.card ι := finrank_range_le_card v

/-- The rank of the columns over `K` is at most their rank over `E`. -/
theorem rank_descend {ι : Type} [Fintype ι] (C : ι → Finset ℕ) (α : E) {β : Type}
    (col : β → E⟦X⟧) :
    famRank (fun p => ob C (α : K) (PowerSeries.map (algebraMap E K) (col p))) ≤
      famRank (fun p => ob C α (col p)) := by
  have h : (fun p => ob C (α : K) (PowerSeries.map (algebraMap E K) (col p))) =
      fun p => algebraMap E K ∘ ob C α (col p) := funext fun p => ob_map E C α (col p)
  rw [h]
  exact finrank_map_le (algebraMap E K) fun p => ob C α (col p)

end Descent

/-! ### Numerical choices -/

/-- The choice of `d`: `d^{t-r/k}` beats `d^{t-1}`, because `k > r`. -/
theorem choose_degree (A : ℝ) {c : ℝ} (hc : 0 < c) {a r : ℕ} (ht : 0 < a + r) (n₀ : ℕ) :
    ∃ d : ℕ, n₀ ≤ d ∧ 0 < d ∧ A * (3 * d : ℝ) ^ (a + r - 1) ≤ c * rankX d a r := by
  have ex : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
  have lim : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop ex).comp tendsto_natCast_atTop_atTop
  obtain ⟨d, h1, h2, h3⟩ := ((lim.eventually_ge_atTop (A * 3 ^ (a + r - 1) / c)).and
    ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0))).exists
  refine ⟨d, h2, h3, ?_⟩
  have d0 : (0 : ℝ) < d := by exact_mod_cast h3
  have e1 : rankX d a r = (d : ℝ) ^ (a + r - 1) * (d : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
    unfold rankX
    rw [← Real.rpow_natCast, ← Real.rpow_add d0]
    congr 1
    have h4 : ((a + r - 1 : ℕ) : ℝ) = ((a + r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    have h5 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h4]
    field_simp
    push_cast
    ring
  rw [div_le_iff₀ hc] at h1
  rw [e1, mul_pow]
  have h6 := mul_le_mul_of_nonneg_left h1 (pow_nonneg d0.le (a + r - 1))
  calc A * (3 ^ (a + r - 1) * (d : ℝ) ^ (a + r - 1))
      = (d : ℝ) ^ (a + r - 1) * (A * 3 ^ (a + r - 1)) := by ring
    _ ≤ _ := h6
    _ = _ := by ring

theorem dens_pos {q : ℕ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) : 0 < dens q η := by
  unfold dens
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h : 0 < ⌈200 * Real.pi * q / η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h' : (0 : ℝ) < ⌈200 * Real.pi * q / η⌉₊ := by exact_mod_cast h
  positivity

theorem rankC_pos {q : ℕ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (a r : ℕ) : 0 < rankC q η a r := by
  have h := dens_pos hq hη
  unfold rankC
  positivity

/-- The elementary estimates at a large scale. -/
theorem scale_estimates (c₃ : ℝ) (h₃ : 0 ≤ c₃) {J η : ℝ} (hJ : 1 ≤ J) (hη : η ≤ 1) :
    ∀ᶠ H : ℝ in atTop, (H + 1) * c₃ ≤ Real.exp (2 * Real.log H) ∧
      Real.log (((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.log H ∧
      J * H + η * scaleG H / 50 + scaleG H < ((⌊2 * J * H⌋₊ + 1 : ℕ) : ℝ) ∧
      Real.log H ^ 2 - 1 ≤ scaleG H ∧ (scaleG H : ℝ) ≤ Real.log H ^ 2 := by
  have small := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [small, eventually_ge_atTop (2 * c₃ + 1), eventually_ge_atTop (2 * J + 2)]
    with H h1 h2 h3
  have H1 : 1 ≤ H := by linarith
  have H0 : 0 < H := by linarith
  have sqe : Real.exp (2 * Real.log H) = H ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log H0, sq]
  have fl : (⌊2 * J * H⌋₊ : ℝ) ≤ 2 * J * H := Nat.floor_le (by positivity)
  have fl' : 2 * J * H < (⌊2 * J * H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have g1 : (scaleG H : ℝ) ≤ Real.log H ^ 2 := Nat.floor_le (by positivity)
  have g2 : Real.log H ^ 2 < (scaleG H : ℝ) + 1 := Nat.lt_floor_add_one _
  have g0 : (0 : ℝ) ≤ scaleG H := Nat.cast_nonneg _
  simp only [id, Real.norm_eq_abs, abs_of_pos H0, abs_of_nonneg (sq_nonneg (Real.log H))] at h1
  refine ⟨?_, ?_, ?_, by linarith, g1⟩
  · rw [sqe]
    nlinarith
  · push_cast
    rw [← Real.log_exp (2 * Real.log H), sqe]
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  · push_cast
    have g3 : η * scaleG H / 50 ≤ scaleG H / 50 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left g0 hη) (by norm_num)
    nlinarith

/-! ### The assembly at a normalized place -/

section Assembly
variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
  (B : Fin a ⊕ Fin r → L → RowRing S)

/-- The tails are supported on `𝒩` through degree `2JH`. -/
theorem tail_supp {J H : ℝ} (hJH : 0 ≤ 2 * J * H) (j : Fin a ⊕ Fin r) :
    SuppOn (⌊2 * J * H⌋₊ + 1) (Fam.wit S (listSupport B) J H) (tail hs B H j) := by
  intro n hn h0
  obtain ⟨n0, s, hsT, hBs, hsn⟩ := tailB_witness (symExp hs (B j)) (Fam.Bscale S H) h0
  exact ⟨n0, le_of_lt_floor_succ hJH hn, s, symSupport_sub B j hsT, hBs, hsn⟩

theorem supp_of_map (E : IntermediateField ℚ K) {R : ℕ} {A : Set ℕ} {f : E⟦X⟧} {g : Series}
    (h : PowerSeries.map (algebraMap E K) f = g) (hg : SuppOn R A g) : SuppOn R A f := by
  intro n hn h0
  refine hg n hn ?_
  rw [← h, PowerSeries.coeff_map]
  exact (map_ne_zero _).mpr h0

/-- The choice of `ρ` and `η`. -/
theorem choose_rho_eta {e Cα lam : ℝ} (he : 1 ≤ e) (hCα : 0 ≤ Cα) (hlam : 0 < lam) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ η ≤ 1 / 20 ∧ (e + 1) * ρ + Cα * η < lam / 2 := by
  have hη : 0 < min (1 / 20 : ℝ) (lam / (8 * (Cα + 1))) := lt_min (by norm_num) (by positivity)
  refine ⟨lam / (8 * (e + 1)), min (1 / 20) (lam / (8 * (Cα + 1))), by positivity, hη,
    min_le_left _ _, ?_⟩
  have h1 : (e + 1) * (lam / (8 * (e + 1))) = lam / 8 := by field_simp
  have h3 : Cα * min (1 / 20) (lam / (8 * (Cα + 1))) ≤ (Cα + 1) * (lam / (8 * (Cα + 1))) :=
    mul_le_mul (by linarith) (min_le_right _ _) hη.le (by linarith)
  have h4 : (Cα + 1) * (lam / (8 * (Cα + 1))) = lam / 8 := by field_simp
  linarith

section Columns
variable {d : ℕ} {E : IntermediateField ℚ K} (Ef : Finset ℕ) (yE : Fin a → E⟦X⟧)
  (fE : Fin r → E⟦X⟧)

/-- The columns `z^j 𝐲^ν 𝐟^μ`. -/
def colE (x : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d)) : E⟦X⟧ :=
  PowerSeries.X ^ (x.1.1 : ℕ) * (ynu yE x.1.2 * fmu fE x.2.2)

variable {Ef yE fE}

theorem rank_over {H : ℝ} (hy : ∀ σ, PowerSeries.map (algebraMap E K) (yE σ) = tail hs B H (Sum.inl σ))
    (hf : ∀ ρ, PowerSeries.map (algebraMap E K) (fE ρ) = tail hs B H (Sum.inr ρ))
    {ι : Type} [Fintype ι] (C : ι → Finset ℕ) (α : E) :
    famRank (fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
        ob C (α : K) (PowerSeries.X ^ (p.1.1 : ℕ) *
          (ynu (fun σ' => tail hs B H (Sum.inl σ')) p.1.2 *
            fmu (fun ρ => tail hs B H (Sum.inr ρ)) p.2.2))) ≤
      famRank (fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
        ob C α (colE Ef yE fE p)) := by
  refine le_trans (le_of_eq ?_) (rank_descend E C α (colE Ef yE fE))
  congr 1
  funext p
  congr 1
  simp only [colE, map_mul, map_pow, PowerSeries.map_X, map_ynu, map_fmu, hy, hf]

theorem rank_card {H : ℕ} (hEf : ∀ j ∈ Ef, (j : ℝ) ≤ H) {ι : Type} (C : ι → Finset ℕ) (α : E) :
    (famRank (fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
        ob C α (colE Ef yE fE p)) : ℝ) ≤ ((H : ℝ) + 1) *
      ((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Fin (r + 1) × Expo r d) : ℕ) : ℝ) := by
  have h1 := famRank_le_card (fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
    ob C α (colE Ef yE fE p))
  have h2 : Ef.card ≤ H + 1 := by
    have : Ef ⊆ range (H + 1) := fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hEf j hj))
    simpa using card_le_card this
  have h3 : Fintype.card ((↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d)) =
      Ef.card * (Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Fin (r + 1) × Expo r d)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, mul_assoc]
  rw [h3] at h1
  exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)

end Columns

/-- The conclusion of `RankShape` at a scale. -/
def RankAt (α : K) (q d : ℕ) (J η : ℝ) (H : ℝ) : Prop :=
  ∃ (Ef : Finset ℕ) (Cl : Set ℕ), (∀ j ∈ Ef, (j : ℝ) ≤ H) ∧
    Cl ⊆ Fam.wit S (listSupport B) J H ∧
    (∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums (Fam.wit S (listSupport B) J H) ((r + 2) * d),
      ∀ n' ∈ Sums (Fam.wit S (listSupport B) J H) ((r + 2) * d),
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
        |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
          (q : ℤ) ∣ (n : ℤ) - n' ∧
          (n ∈ Sums Cl ((r + 2) * d) → n' ∈ Sums Cl ((r + 2) * d) → j + n = j' + n')) ∧
    rankC q η a r * (H / scaleG H) * rankX d a r ≤
      Module.finrank K (Submodule.span K (Set.range
        fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
          ob (pk (pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
              (scaleG H) (J * H)) α
            (PowerSeries.X ^ (p.1.1 : ℕ) * (ynu (fun σ' => tail hs B H (Sum.inl σ')) p.1.2 *
              fmu (fun ρ => tail hs B H (Sum.inr ρ)) p.2.2))))

/-- The transfer at a large scale, for fixed constants. -/
theorem scale_transfer (pos : 0 < a + r) {F : Type} [NormedField F] [CompleteSpace F]
    (φ : K →+* F) (ln : LocalNorm φ) {α : K} {E : IntermediateField ℚ K} [NumberField E] {αE : E}
    (eα : (αE : K) = α) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * αE))
    {u d q e' : ℕ} {ρ η lam C J KT K₃ ε Kd c₁ Xd : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hη20 : η ≤ 1 / 20)
    (choice : (Module.finrank ℚ E + 1) * ρ + (Module.finrank ℚ E + 1) * calpha aα αE / 50 * η <
      lam / 2) (hlamα : ‖φ α‖ = Real.exp (-lam)) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hKT : 0 ≤ KT)
    (hK₃ : 0 ≤ K₃) (ec₁ : c₁ = rankC q η a r) (eXd : Xd = rankX d a r) (htd : a + r ≤ d)
    (hpos : 0 < ρ * c₁ * Xd)
    (hdeg : 4 * Module.finrank ℚ E * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (a + r - 1)) ≤
      ρ * c₁ * Xd)
    (eKd : Kd = 8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) / (ρ * c₁ * Xd))
    (hεle : 8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) * ε ≤ ρ * c₁ * Xd) :
    ∃ H₀ C₂ : ℝ, ∀ H : ℕ, H₀ ≤ H → RankAt hs B α q d J η H →
      (∃ (yE : Fin a → E⟦X⟧) (fE : Fin r → E⟦X⟧) (τy : Fin a → E) (τf : Fin r → E) (QT : ℕ)
        (hT Bv : ℝ), SeriesAt hs B φ α E αE J KT e' H yE fE τy τf QT hT Bv ∧
          CountAt hs B φ α E αE d u C ρ ε K₃ H τy τf) →
      ∀ R₀ : MvPolynomial (Fin a ⊕ Fin r) (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
        Kd * ell R₀ ≤ H →
        Real.exp (-(C₂ * H)) ≤ ‖evalInt φ (values51 φ α fun j => action hs (B j)) R₀‖ := by
  have hlamα' : ‖resE φ E αE‖ = Real.exp (-lam) := by
    rw [← hlamα, ← eα]
    rfl
  obtain ⟨H₀, C₂, -, -, main⟩ := thintransfer_rank (resE φ E) (ln.liou E) αE haα hint
    (s := a) (r := r) (d := d) (c := e') (J := J) (KS := 2) (KT := KT) (KR := 2) (K₃ := K₃)
    hρ.le hη.le (by linarith) rfl choice hlamα' hC (by linarith) (by norm_num) hKT (by norm_num)
    hK₃
  have est := tendsto_natCast_atTop_atTop.eventually (scale_estimates
    ((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Fin (r + 1) × Expo r d) : ℕ) : ℝ)
    (Nat.cast_nonneg _) hJ (show η ≤ 1 by linarith))
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp est
  refine ⟨max H₀ H₁, C₂, ?_⟩
  rintro H hH ⟨Ef, Cl, hEf, hCl, hpw, hrank⟩ ⟨yE, fE, τy, τf, QT, hT, Bv, sd, Q, hQ, hQlog, box⟩
    R₀ hdeg0 hdegu hKH
  obtain ⟨est1, est2, est3, est4, est5⟩ := hH₁ H (by exact_mod_cast (le_max_right _ _).trans hH)
  obtain ⟨m, b, Vbox, Yb, inj, hYb, hYb2, hm, lb, first⟩ := box R₀ hdeg0 hdegu
  have hJH : 0 ≤ 2 * J * (H : ℝ) := by positivity
  have hr := rank_over hs B (d := d) (Ef := Ef) sd.y_tail sd.f_tail
    (pk (pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
      (scaleG H) (J * H)) αE
  rw [eα] at hr
  have hrankE := hrank.trans (Nat.cast_le.mpr hr)
  rw [← ec₁, ← eXd] at hrankE
  have hcard := (rank_card (d := d) (yE := yE) (fE := fE) hEf
    (pk (pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
        (scaleG H) (J * H)) αE).trans est1
  have ne : MvPolynomial.map (algebraMap (𝓞 E) E) R₀ ≠ 0 := by
    intro z
    have : R₀ = 0 := MvPolynomial.map_injective _ RingOfIntegers.coe_injective
      (z.trans (map_zero _).symm)
    rw [this, MvPolynomial.totalDegree_zero] at hdeg0
    exact lt_irrefl 0 hdeg0
  have fin := main H (Real.log H) (scaleG (H : ℝ)) ((le_max_left _ _).trans hH) rfl est4 est5
    (scaleG (H : ℝ)) rfl Ef (Fam.wit S (listSupport B) J H) Cl r q (⌊2 * J * (H : ℝ)⌋₊ + 1)
    (J * H) hCl hpw le_rfl est3 est2
    yE fE QT hT Bv sd.QT_pos sd.QT_log sd.hT_one sd.hT_le sd.Bv_one sd.Bv_le sd.y_den sd.f_den
    sd.y_poly sd.f_poly
    (fun σ' => supp_of_map E (sd.y_tail σ') (tail_supp hs B hJH _))
    (fun ρ' => supp_of_map E (sd.f_tail ρ') (tail_supp hs B hJH _))
    τy τf (valXi hs B φ α) sd.y_val sd.f_val hcard Q hQ hQlog
    (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) ne m b Vbox Yb inj hYb hYb2
    (a + r) u R₀.totalDegree c₁ Xd (ell R₀) ε Kd pos htd hdegu hm lb hpos hrankE hdeg eKd hKH
    hεle
  have fin' := fin fun N' sel li => by
    have inj' : Function.Injective (fun i => ((sel i).1, (sel i).2.2)) := by
      intro i i' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      refine li.injective ?_
      simp only at h1 h2
      simp only [h1, h2]
    have h := first Ef hEf N' sel inj'
    refine le_trans (le_of_eq ?_) h
    refine congrArg (fun k : ℕ => Real.log (k : ℝ)) (congrArg Finset.card ?_)
    ext w
    simp only [mem_image]
  have ev : evalInt φ (values51 φ α fun j => action hs (B j)) R₀ =
      MvPolynomial.eval₂Hom (resE φ E) (valXi hs B φ α)
        (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) := by
    rw [MvPolynomial.eval₂Hom_map_hom]
    rfl
  rw [ev]
  exact fin'.1

/-- **Lemma `thintransfer` for the adapted list, at a normalized place**, from the rank bound
(`RankShape`) and the arithmetic data (`SeriesShape`). -/
theorem local_transfer {p : ℕ} (hp : p ∈ S) (pos : 0 < a + r) {g : ℕ} (xt : Fin g → S → ℝ)
    {α : K} (nz : α ≠ 0) (rank : RankShape hs B ⟨p, hp⟩ xt α) (series : SeriesShape hs B α)
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) (ln : LocalNorm φ)
    (lt : ‖φ α‖ < 1) (u : ℕ) (E₀ : IntermediateField ℚ K) [NumberField E₀] :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧
      ∃ (c : ℝ) (N : ℕ) (Kd : ℝ), 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ Kd ∧
        TransferBound (listSupport B) ⟨p, hp⟩ xt c N Kd φ
          (values51 φ α fun j => action hs (B j)) u E := by
  -- List
  obtain ⟨q, c, hq, hc0, hc, rk⟩ := rank
  -- Point
  obtain ⟨E, nf, αE, aα, C, le, eα, haα, hint, hC, sr⟩ := series E₀
  have αn : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr nz)
  obtain ⟨lam, elam⟩ : ∃ lam : ℝ, lam = -Real.log ‖φ α‖ := ⟨_, rfl⟩
  have hlam : 0 < lam := elam ▸ neg_pos.mpr (Real.log_neg αn lt)
  have hlamα : ‖φ α‖ = Real.exp (-lam) := by rw [elam, neg_neg, Real.exp_log αn]
  have he : (1 : ℝ) ≤ Module.finrank ℚ E := Nat.one_le_cast.mpr Module.finrank_pos
  have hCα0 : 0 ≤ (Module.finrank ℚ E + 1) * calpha aα αE / 50 := by
    have := calpha_nonneg αE haα
    positivity
  obtain ⟨ρ, η, hρ, hη, hη20, choice⟩ := choose_rho_eta he hCα0 hlam
  obtain ⟨c₁, ec₁⟩ : ∃ c₁ : ℝ, c₁ = rankC q η a r := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := ec₁ ▸ rankC_pos hq hη a r
  -- Degree
  obtain ⟨d, hd1, hd0, hdeg⟩ := choose_degree (4 * Module.finrank ℚ E * (C + 2) * u)
    (mul_pos hρ hc₁) pos (max u (a + r))
  have hud : u ≤ d := (le_max_left _ _).trans hd1
  have htd : a + r ≤ d := (le_max_right _ _).trans hd1
  obtain ⟨Xd, eXd⟩ : ∃ Xd : ℝ, Xd = rankX d a r := ⟨_, rfl⟩
  have hXd : 0 < Xd := eXd ▸ Real.rpow_pos_of_pos (by exact_mod_cast hd0) _
  have hdeg' : 4 * Module.finrank ℚ E * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (a + r - 1)) ≤
      ρ * c₁ * Xd := by
    rw [eXd]
    exact le_trans (le_of_eq (by ring)) hdeg
  have hpos : 0 < ρ * c₁ * Xd := by positivity
  have hch : (0 : ℝ) < ((a + r + 2 * d).choose (a + r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨Kd, eKd⟩ : ∃ Kd : ℝ, Kd = 8 * Module.finrank ℚ E *
    ((a + r + 2 * d).choose (a + r) : ℝ) / (ρ * c₁ * Xd) := ⟨_, rfl⟩
  have hKd : 0 ≤ Kd := by
    rw [eKd]
    positivity
  obtain ⟨J₀, rkJ⟩ := rk d hd0
  obtain ⟨J, hJ₀, hJ⟩ : ∃ J : ℝ, J₀ < J ∧ 1 ≤ J :=
    ⟨max J₀ 0 + 1, by linarith [le_max_left J₀ 0], by linarith [le_max_right J₀ 0]⟩
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧
      (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N := by
    refine ⟨⌈(400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2⌉₊ + 1, Nat.succ_pos _,
      (Nat.le_ceil _).trans ?_⟩
    push_cast
    linarith
  refine ⟨E, nf, le, c, N, Kd, hc0, hc, hKd, ?_⟩
  -- Families
  intro τ ν κ hF σ hσ
  have rkH := tendsto_natCast_atTop_atTop.eventually
    (rkJ J hJ₀ N hN0 τ ν κ hF σ η hσ hη (by linarith) hN)
  obtain ⟨KT, K₃, e', hKT, hK₃, srH⟩ := sr F φ ln lt d u hd0 hud J ρ hJ hρ
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧
      8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) * ε ≤ ρ * c₁ * Xd := by
    refine ⟨ρ * c₁ * Xd / (8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ)),
      by positivity, le_of_eq ?_⟩
    field_simp
  -- Scale
  obtain ⟨H₀, C₂, main⟩ := scale_transfer hs B pos φ ln eα haα hint (q := q) (u := u)
    (e' := e') (C := C) (J := J) (KT := KT) (K₃ := K₃) hρ hη hη20 choice hlamα hC hJ hKT hK₃
    ec₁ eXd htd hpos hdeg' eKd hεle
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp (rkH.and (srH ε hε))
  refine ⟨max H₀ H₁, C₂, fun H hH hNR R₀ hdeg0 hdegu hKH => ?_⟩
  obtain ⟨rkA, srA⟩ := hH₁ H (by exact_mod_cast (le_max_right _ _).trans hH)
  exact main H ((le_max_left _ _).trans hH) (rkA hNR) srA R₀ hdeg0 hdegu hKH

end Assembly

/-! ### Every place -/

/-- `TransferBound` at a finite place from the bound for the normalized norm. -/
theorem transfer_power {S : Alphabet} (T : Set ℕ) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    {c : ℝ} {N : ℕ} {Kd : ℝ} {E₁ : Type} [Field E₁] [NumberField E₁] (v : FinitePlace E₁)
    (φ : K →+* I4Descenso.evaluationField (.inr v)) {α : K} {J : Type} [Fintype J]
    (f : J → Series) {u : ℕ} {E : IntermediateField ℚ K} [NumberField E]
    (h : TransferBound T pS xt c N Kd (finitePowerEmbedding v φ)
      (values51 (finitePowerEmbedding v φ) α f) u E) :
    TransferBound T pS xt c N Kd φ (values51 φ α f) u E := by
  intro τ ν κ hF σ hσ
  obtain ⟨H₀, C₂, bd⟩ := h τ ν κ hF σ hσ
  refine ⟨H₀, Module.finrank ℚ E₁ * C₂, fun H hH hNR R₀ h0 hu hK => ?_⟩
  have b := finitePowerExpBound v _ _ (bd H hH hNR R₀ h0 hu hK)
  have e : WithAbs.equiv (finitePowerAbs v) (evalInt (finitePowerEmbedding v φ)
      (values51 (finitePowerEmbedding v φ) α f) R₀) = evalInt φ (values51 φ α f) R₀ := by
    unfold evalInt
    change (WithAbs.equiv (finitePowerAbs v)).toRingHom _ = _
    rw [MvPolynomial.map_eval₂Hom]
    have w : (fun i => (WithAbs.equiv (finitePowerAbs v)).toRingHom
        (values51 (finitePowerEmbedding v φ) α f i)) = values51 φ α f :=
      funext (finitePowerValues v φ α f)
    rw [w]
    rfl
  rw [e] at b
  refine le_trans (le_of_eq ?_) b
  congr 1
  ring

/-- **`TransferBoundHypothesis` from the two halves.** -/
theorem transferBound_of_shapes
    (rank : ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (a r : ℕ)
      (B : Fin a ⊕ Fin r → L → RowRing S) (p : ℕ) (hp : p ∈ S), Adapted hs p B →
      ∀ (g : ℕ) (xt : Fin g → S → ℝ),
        Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt →
        ∀ α : K, α ≠ 0 → RankShape hs B ⟨p, hp⟩ xt α)
    (series : ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (a r : ℕ)
      (B : Fin a ⊕ Fin r → L → RowRing S) (p : ℕ), Adapted hs p B →
      ∀ α : K, α ≠ 0 → SeriesShape hs B α) :
    TransferBoundHypothesis := by
  intro S hs L a r B p hp pos ad g xt hxt E₁ _ _ v φ α nz lt u _ E₀ _
  have rk := rank S hs L a r B p hp ad g xt hxt α nz
  have sr := series S hs L a r B p ad α nz
  cases v with
  | inl w =>
    change K →+* ℂ at φ
    exact local_transfer hs B hp pos xt nz rk sr φ (localNorm_complex φ) lt u E₀
  | inr w =>
    obtain ⟨E, nf, le, c, N, Kd, h1, h2, h3, h⟩ := local_transfer hs B hp pos xt nz rk sr
      (finitePowerEmbedding w φ) (localNorm_finite w φ) (finitePowerContracting w φ lt) u E₀
    exact ⟨E, nf, le, c, N, Kd, h1, h2, h3, transfer_power _ _ _ w φ _ h⟩

end
end CandidateI.Thin.Final
