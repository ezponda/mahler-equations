import AppendixA.Compare.Tools

/-!
# Run 173 · rank and degree from two-sided Hilbert bounds

Used for Lemma A.5 (upper bound), mult.tex 243–267 (II-R10-rc2).

* `dim_deg_of_bounds`: `r₁ C(n+e, e) ≤ h_Q(n+c)` for all `n` and `h_Q(m) ≤ r₂ C(m+c+e, e)` for
  all `m` give `dim Q = e` and `r₁ ≤ deg Q ≤ r₂`;
* `IndP`: elements `b_μ` (`μ ∈ S`) independent over the polynomial ring in `z`;
* `hilbert_lower`, `hilbert_upper`: the two bounds from such elements and a common
  denominator `δ`;
* `rank_deg`: hence `dim Q = #z` and `deg Q = #S`.
-/

noncomputable section

namespace A173

open MvPolynomial A152 A158 A160 A163 A167 Filter
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

universe u v w

section Bounds

variable {F : Type u} [Field F] {σ : Type v} [Fintype σ]

/-- Two-sided binomial bounds fix the dimension and bound the degree. -/
lemma dim_deg_of_bounds {Q : Ideal (MvPolynomial σ F)} (hQ : Q.IsPrime) {e r₁ r₂ c : ℕ}
    (hr : 1 ≤ r₁)
    (hlow : ∀ n : ℕ, ((r₁ * (n + e).choose e : ℕ) : ℚ) ≤ hilb Q (n + c))
    (hup : ∀ m : ℕ, (hilb Q m : ℚ) ≤ ((r₂ * (m + c + e).choose e : ℕ) : ℚ)) :
    dimN Q = e ∧ (r₁ : ℚ) ≤ deg Q ∧ deg Q ≤ r₂ := by
  obtain ⟨p, hp⟩ := exists_isHilbPoly Q
  set pl : Polynomial ℚ := (r₁ : ℚ) • Polynomial.preHilbertPoly ℚ e c with hpl
  set pu : Polynomial ℚ := (r₂ : ℚ) •
    (Polynomial.preHilbertPoly ℚ e 0).comp (Polynomial.X + Polynomial.C (c : ℚ)) with hpu
  have hr0 : (r₁ : ℚ) ≠ 0 := by exact_mod_cast (show r₁ ≠ 0 by omega)
  have hlin : (Polynomial.X + Polynomial.C (c : ℚ)).natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hcomp_deg : ((Polynomial.preHilbertPoly ℚ e 0).comp
      (Polynomial.X + Polynomial.C (c : ℚ))).natDegree = e := by
    rw [Polynomial.natDegree_comp, hlin, mul_one, Polynomial.natDegree_preHilbertPoly]
  have hcomp_coeff : ((Polynomial.preHilbertPoly ℚ e 0).comp
      (Polynomial.X + Polynomial.C (c : ℚ))).coeff e = (e.factorial : ℚ)⁻¹ := by
    have h := Polynomial.leadingCoeff_comp (p := Polynomial.preHilbertPoly ℚ e 0)
      (q := Polynomial.X + Polynomial.C (c : ℚ)) (by rw [hlin]; omega)
    rw [Polynomial.leadingCoeff, hcomp_deg] at h
    rw [h, Polynomial.leadingCoeff_preHilbertPoly, Polynomial.leadingCoeff_X_add_C, one_pow,
      mul_one]
  have hpl_deg : pl.natDegree = e := by
    rw [hpl, Polynomial.natDegree_smul _ hr0, Polynomial.natDegree_preHilbertPoly]
  have hpl_coeff : pl.coeff e = r₁ * (e.factorial : ℚ)⁻¹ := by
    rw [hpl, Polynomial.coeff_smul, Polynomial.coeff_preHilbertPoly_self, smul_eq_mul]
  have hpu_deg : pu.natDegree ≤ e := by
    rw [hpu]; exact (Polynomial.natDegree_smul_le _ _).trans hcomp_deg.le
  have hpu_coeff : pu.coeff e = r₂ * (e.factorial : ℚ)⁻¹ := by
    rw [hpu, Polynomial.coeff_smul, hcomp_coeff, smul_eq_mul]
  have hfact : (0 : ℚ) < e.factorial := by exact_mod_cast Nat.factorial_pos e
  -- eventual comparisons
  have hev_low : ∀ᶠ m : ℕ in atTop, pl.eval (m : ℚ) ≤ p.eval (m : ℚ) := by
    filter_upwards [hp, eventually_ge_atTop c] with m h1 hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [h1, hpl, Polynomial.eval_smul, smul_eq_mul,
      Polynomial.preHilbertPoly_eq_choose_add_sub (F := ℚ) e (k := c) (n := n + c) (by omega),
      show n + c + e - c = n + e by omega]
    have := hlow n
    push_cast at this ⊢
    exact this
  have hev_up : ∀ᶠ m : ℕ in atTop, p.eval (m : ℚ) ≤ pu.eval (m : ℚ) := by
    filter_upwards [hp] with m h1
    rw [h1, hpu, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C,
      show (m : ℚ) + c = ((m + c : ℕ) : ℚ) by push_cast; ring,
      Polynomial.preHilbertPoly_eq_choose_add_sub (F := ℚ) e (k := 0) (n := m + c) (by omega),
      Nat.sub_zero]
    have := hup m
    push_cast at this ⊢
    exact this
  -- positivity of the leading coefficient of `p`
  have hlc : 0 < p.leadingCoeff := by
    have h0 := deg_pos hQ.ne_top
    rw [deg_eq hp, projectiveDegree] at h0
    have hf : (0 : ℚ) < p.natDegree.factorial := by exact_mod_cast Nat.factorial_pos _
    exact pos_of_mul_pos_right h0 hf.le
  have hge : e ≤ p.natDegree :=
    Growth.compare_degree hpl_deg.le (by rw [hpl_coeff]; positivity) hev_low
  have hle : p.natDegree ≤ e :=
    (Growth.compare_degree le_rfl hlc hev_up).trans hpu_deg
  have hpe : p.natDegree = e := le_antisymm hle hge
  have h1 := Growth.compare_coeff (d := e) hpl_deg.le hle hev_low
  have h2 := Growth.compare_coeff (d := e) hle hpu_deg hev_up
  have hpc : p.coeff e = p.leadingCoeff := by rw [← hpe]; rfl
  rw [hpl_coeff, hpc] at h1
  rw [hpu_coeff, hpc] at h2
  refine ⟨by rw [dimN_eq_natDegree hQ hp, hpe], ?_, ?_⟩
  · rw [deg_eq hp, projectiveDegree, hpe]
    calc (r₁ : ℚ) = e.factorial * (r₁ * (e.factorial : ℚ)⁻¹) := by field_simp
      _ ≤ e.factorial * p.leadingCoeff := mul_le_mul_of_nonneg_left h1 hfact.le
  · rw [deg_eq hp, projectiveDegree, hpe]
    calc (e.factorial : ℚ) * p.leadingCoeff ≤ e.factorial * (r₂ * (e.factorial : ℚ)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 hfact.le
      _ = r₂ := by field_simp

end Bounds

section Elements

variable {F : Type u} [Field F] {R : Type v} [CommRing R] [Algebra F R]

/-- `b_μ` (`μ ∈ S`) are independent over the polynomial ring in `z`. -/
def IndP {τ : Type w} {ι : Type*} (z : τ → R) (S : Finset ι) (b : ι → R) : Prop :=
  ∀ p : ι → MvPolynomial τ F, ∑ μ ∈ S, aeval z (p μ) * b μ = 0 → ∀ μ ∈ S, p μ = 0

lemma finrank_restrict (τ : Type w) [Fintype τ] (n : ℕ) :
    Module.finrank F (restrictTotalDegree τ F n) = (n + Nat.card τ).choose (Nat.card τ) := by
  have h := hilbert_ai F (X : τ → MvPolynomial τ F) (algebraicIndependent_X τ F) n
  unfold hilbert at h
  rw [← map_restrict, aeval_X_left, AlgHom.toLinearMap_id, Submodule.map_id] at h
  exact h

lemma productsLe_le_of_mem {σ : Type*} {τ : Type w} {y : σ → R} {z : τ → R}
    (hz : ∀ i, z i ∈ productsLe F y 1) (n : ℕ) : productsLe F z n ≤ productsLe F y n := by
  unfold productsLe
  refine pow_le_pow_left' (Submodule.span_le.mpr ?_) n
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · have := hz i
    rwa [productsLe, pow_one] at this

lemma finrank_productsLe_le {τ : Type w} [Fintype τ] (z : τ → R) (n : ℕ) :
    Module.finrank F (productsLe F z n) ≤ (n + Nat.card τ).choose (Nat.card τ) := by
  rw [← map_restrict, ← finrank_restrict (F := F) τ n]
  exact Submodule.finrank_map_le _ _

/-- Lower bound: `#S · C(n + #z, #z) ≤ h(n + c)`. -/
lemma hilbert_lower {σ : Type*} [Finite σ] {τ : Type w} [Fintype τ] {ι : Type*} (y : σ → R)
    (z : τ → R) (hz : ∀ i, z i ∈ productsLe F y 1) (S : Finset ι) (b : ι → R) {c : ℕ}
    (hb : ∀ μ ∈ S, b μ ∈ productsLe F y c) (hind : IndP (F := F) z S b) (n : ℕ) :
    S.card * (n + Nat.card τ).choose (Nat.card τ) ≤ hilbert F y (n + c) := by
  classical
  let W := restrictTotalDegree τ F n
  have hmem : ∀ f : S → W, ∑ μ : S, aeval z ((f μ : W) : MvPolynomial τ F) * b μ ∈
      productsLe F y (n + c) := by
    intro f
    refine Submodule.sum_mem _ fun μ _ => ?_
    rw [productsLe, pow_add]
    refine Submodule.mul_mem_mul ?_ ?_
    · have h1 := aeval_productsLe (K := F) ((mem_restrictTotalDegree _ _ _).mp (f μ).2) z
      have h2 := productsLe_le_of_mem hz n h1
      rwa [productsLe] at h2
    · have := hb μ μ.2
      rwa [productsLe] at this
  let Φ : (S → W) →ₗ[F] productsLe F y (n + c) :=
    { toFun := fun f => ⟨∑ μ : S, aeval z ((f μ : W) : MvPolynomial τ F) * b μ, hmem f⟩
      map_add' := fun f g => by
        ext
        simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        ext
        simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, smul_mul_assoc,
          RingHom.id_apply, Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : ∑ μ : S, aeval z ((f μ : W) : MvPolynomial τ F) * b μ = 0 :=
      congrArg Subtype.val hf
    let p : ι → MvPolynomial τ F := fun μ => if h : μ ∈ S then (f ⟨μ, h⟩ : W) else 0
    have hsum : ∑ μ ∈ S, aeval z (p μ) * b μ = 0 := by
      rw [← Finset.sum_attach]
      refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) h0
      simp only [p, μ.2]
      rfl
    funext μ
    have := hind p hsum μ μ.2
    simp only [p, μ.2, dite_true] at this
    exact Subtype.ext this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, finrank_restrict, smul_eq_mul,
    Finset.card_univ, Fintype.card_coe] at h
  exact h

/-- Upper bound from a common denominator: `δ · F[y]_{≤m} ⊆ Σ_μ b_μ F[z]_{≤ m+c}`. -/
lemma hilbert_upper [IsDomain R] {σ : Type*} [Finite σ] {τ : Type w} [Fintype τ] {ι : Type*}
    (y : σ → R) (z : τ → R) (S : Finset ι) (b : ι → R) {c : ℕ} {δ : R} (hδ : δ ≠ 0)
    (hU : ∀ m, (productsLe F y m).map (LinearMap.mulLeft F δ) ≤
      S.sup fun μ => (productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) (m : ℕ) :
    hilbert F y m ≤ S.card * (m + c + Nat.card τ).choose (Nat.card τ) := by
  have hfin : ∀ μ, Module.Finite F
      ((productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) :=
    fun _ => Module.Finite.map _ _
  obtain ⟨hfs, hle⟩ := finrank_sup_le
    (fun μ => (productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) S
  have hinj : Function.Injective (LinearMap.mulLeft F δ) := mul_right_injective₀ hδ
  have e1 : Module.finrank F ((productsLe F y m).map (LinearMap.mulLeft F δ)) =
      hilbert F y m := by
    unfold hilbert
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm
  rw [← e1]
  refine (Submodule.finrank_mono (hU m)).trans (hle.trans ?_)
  calc ∑ μ ∈ S, Module.finrank F ((productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ)))
      ≤ ∑ _μ ∈ S, (m + c + Nat.card τ).choose (Nat.card τ) :=
        Finset.sum_le_sum fun μ _ =>
          (Submodule.finrank_map_le _ _).trans (finrank_productsLe_le z _)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end Elements

section RankDeg

variable {F : Type u} [Field F] {σ : Type v} [Fintype σ]

/-- mult.tex 243–267 (degree of a generic section): elements of `F[σ]/Q` that are independent over
`F[z]` and span it up to a common denominator determine `dim Q = #z` and `deg Q = #S`. -/
theorem rank_deg {Q : Ideal (MvPolynomial σ F)} (hQ : Q.IsPrime) {τ : Type w} [Fintype τ]
    {ι : Type*} (z : τ → MvPolynomial σ F ⧸ Q) (hz : ∀ i, z i ∈ productsLe F (coord Q) 1)
    (S : Finset ι) (b : ι → MvPolynomial σ F ⧸ Q) {c : ℕ}
    (hb : ∀ μ ∈ S, b μ ∈ productsLe F (coord Q) c) (hind : IndP (F := F) z S b)
    {δ : MvPolynomial σ F ⧸ Q} (hδ : δ ≠ 0)
    (hU : ∀ m, (productsLe F (coord Q) m).map (LinearMap.mulLeft F δ) ≤
      S.sup fun μ => (productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ)))
    (hS : 1 ≤ S.card) :
    dimN Q = Nat.card τ ∧ deg Q = S.card := by
  have := hQ
  obtain ⟨h1, h2, h3⟩ := dim_deg_of_bounds (r₁ := S.card) (r₂ := S.card) (c := c) hQ hS
    (fun n => by
      rw [hilb_eq]
      exact_mod_cast hilbert_lower (coord Q) z hz S b hb hind n)
    (fun m => by
      rw [hilb_eq]
      exact_mod_cast hilbert_upper (coord Q) z S b hδ hU m)
  exact ⟨h1, le_antisymm h3 h2⟩

end RankDeg

end A173
