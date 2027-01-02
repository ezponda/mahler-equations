import AppendixA.HilbertLower.Descent
import AppendixA.HilbertUpper.Base

/-!
# The count for a radical ideal (mult.tex 450–452, in the form used here)

* `deg_le_of_bounds`: `A173.dim_deg_of_bounds` for an ideal `≠ ⊤` (no primality), degree part;
* `hilbert_upper'`: `A173.hilbert_upper` with an injective multiplication instead of a domain;
* `base_lower`: for `A = k[x]/I`, a Noether cover `G` over `k[z]`, `δ(z)` regular for `δ ≠ 0`, and a finite family
  `b_μ ∈ k[y]_{≤c}` (`μ ∈ M`) such that every `g ∈ G` is a `k[z]`-combination of the `b_μ` up to some `D(z)`:
  a subfamily `S' ⊆ M` with `deg I ≤ #S'` and `#S'·C(n+e, e) ≤ h_I(n + c)`.
-/

namespace A186

open MvPolynomial A152 A158 A160 A163 A167 A173 Filter
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

noncomputable section

section Bounds

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ]

/-- Two-sided binomial bounds bound the degree of any ideal `≠ ⊤`. -/
lemma deg_le_of_bounds {Q : Ideal (MvPolynomial σ F)} (hQ : Q ≠ ⊤) {e r₁ r₂ c : ℕ}
    (hr : 1 ≤ r₁)
    (hlow : ∀ n : ℕ, ((r₁ * (n + e).choose e : ℕ) : ℚ) ≤ hilb Q (n + c))
    (hup : ∀ m : ℕ, (hilb Q m : ℚ) ≤ ((r₂ * (m + c + e).choose e : ℕ) : ℚ)) :
    deg Q ≤ r₂ := by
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
    have h0 := deg_pos hQ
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
  rw [deg_eq hp, projectiveDegree, hpe]
  calc (e.factorial : ℚ) * p.leadingCoeff ≤ e.factorial * (r₂ * (e.factorial : ℚ)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 hfact.le
    _ = r₂ := by field_simp

end Bounds

section Elements

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]

/-- `A173.hilbert_upper` with an injective multiplication by `δ` in place of a domain. -/
lemma hilbert_upper' {σ : Type*} [Finite σ] {τ : Type*} [Fintype τ] {ι : Type*}
    (y : σ → R) (z : τ → R) (S : Finset ι) (b : ι → R) {c : ℕ} {δ : R}
    (hinj : Function.Injective (LinearMap.mulLeft F δ))
    (hU : ∀ m, (productsLe F y m).map (LinearMap.mulLeft F δ) ≤
      S.sup fun μ => (productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) (m : ℕ) :
    hilbert F y m ≤ S.card * (m + c + Nat.card τ).choose (Nat.card τ) := by
  have hfin : ∀ μ, Module.Finite F
      ((productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) :=
    fun _ => Module.Finite.map _ _
  obtain ⟨hfs, hle⟩ := finrank_sup_le
    (fun μ => (productsLe F z (m + c)).map (LinearMap.mulLeft F (b μ))) S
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

/-- `A173.rhs_mul` for an indexed family. -/
lemma rhs_mul' {e : ℕ} (τ : Fin e → R) {ι : Type*} (S : Finset ι) (b : ι → R) {a c : ℕ} {x t : R}
    (hx : x ∈ S.sup fun μ => (productsLe F τ a).map (LinearMap.mulLeft F (b μ)))
    (ht : t ∈ productsLe F τ c) :
    x * t ∈ S.sup fun μ => (productsLe F τ (a + c)).map (LinearMap.mulLeft F (b μ)) := by
  have : (S.sup fun μ => (productsLe F τ a).map (LinearMap.mulLeft F (b μ))) ≤
      (S.sup fun μ => (productsLe F τ (a + c)).map (LinearMap.mulLeft F (b μ))).comap
        (LinearMap.mulRight F t) := by
    refine Finset.sup_le fun μ hμ => ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_assoc]
    refine Finset.le_sup (f := fun μ => (productsLe F τ (a + c)).map (LinearMap.mulLeft F (b μ)))
      hμ ⟨s * t, ?_, rfl⟩
    rw [productsLe, pow_add]
    exact Submodule.mul_mem_mul hs ht
  exact this hx

lemma rhs_mono' {e : ℕ} (τ : Fin e → R) {ι : Type*} (S : Finset ι) (b : ι → R) {a c : ℕ} (h : a ≤ c) :
    (S.sup fun μ => (productsLe F τ a).map (LinearMap.mulLeft F (b μ))) ≤
      S.sup fun μ => (productsLe F τ c).map (LinearMap.mulLeft F (b μ)) :=
  Finset.sup_mono_fun fun _ _ => Submodule.map_mono (productsLe_mono τ h)

end Elements

section Lower

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {e : ℕ} (z : Fin e → B)

/-- Combinations through an intermediate family. -/
lemma trans_comb {ι ι' : Type*} (M : Finset ι) (bM : ι → B) (S : Finset ι') (bS : ι' → B) {g : B}
    (hg : ∃ D : MvPolynomial (Fin e) k, D ≠ 0 ∧ ∃ q : ι → MvPolynomial (Fin e) k,
      aeval z D * g = ∑ μ ∈ M, aeval z (q μ) * bM μ)
    (hM : ∀ μ ∈ M, ∃ δ : MvPolynomial (Fin e) k, δ ≠ 0 ∧ ∃ r : ι' → MvPolynomial (Fin e) k,
      aeval z δ * bM μ = ∑ ν ∈ S, aeval z (r ν) * bS ν) :
    ∃ D : MvPolynomial (Fin e) k, D ≠ 0 ∧ ∃ Q : ι' → MvPolynomial (Fin e) k,
      aeval z D * g = ∑ ν ∈ S, aeval z (Q ν) * bS ν := by
  classical
  obtain ⟨D, hD, q, hq⟩ := hg
  choose! δ hδ r hr using hM
  refine ⟨(∏ μ ∈ M, δ μ) * D, mul_ne_zero (Finset.prod_ne_zero_iff.mpr hδ) hD,
    fun ν => ∑ μ ∈ M, q μ * (∏ μ' ∈ M.erase μ, δ μ') * r μ ν, ?_⟩
  rw [map_mul, mul_assoc, hq, Finset.mul_sum]
  have : ∀ μ ∈ M, aeval z (∏ μ ∈ M, δ μ) * (aeval z (q μ) * bM μ) =
      ∑ ν ∈ S, aeval z (q μ * (∏ μ' ∈ M.erase μ, δ μ') * r μ ν) * bS ν := by
    intro μ hμ
    rw [← Finset.mul_prod_erase M δ hμ, map_mul]
    calc aeval z (δ μ) * aeval z (∏ μ' ∈ M.erase μ, δ μ') * (aeval z (q μ) * bM μ)
        = aeval z (q μ) * aeval z (∏ μ' ∈ M.erase μ, δ μ') * (aeval z (δ μ) * bM μ) := by ring
      _ = _ := by
        rw [hr μ hμ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_mul, map_mul]
        ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

/-- A common denominator with bounded degree (as in `A173.base`). -/
lemma common_den {ι' : Type*} (G : Finset B) (S : Finset ι') (bS : ι' → B)
    (hG : ∀ g ∈ G, ∃ D : MvPolynomial (Fin e) k, D ≠ 0 ∧ ∃ Q : ι' → MvPolynomial (Fin e) k,
      aeval z D * g = ∑ ν ∈ S, aeval z (Q ν) * bS ν) :
    ∃ Δ : MvPolynomial (Fin e) k, Δ ≠ 0 ∧ ∃ c₁ : ℕ, ∀ g ∈ G,
      aeval z Δ * g ∈ S.sup fun ν => (productsLe k z c₁).map (LinearMap.mulLeft k (bS ν)) := by
  classical
  choose! D hD Q hQ using hG
  refine ⟨∏ g ∈ G, D g, Finset.prod_ne_zero_iff.mpr hD,
    (G ×ˢ S).sup fun gb => ((∏ g' ∈ G.erase gb.1, D g') * Q gb.1 gb.2).totalDegree,
    fun g hg => ?_⟩
  have h1 : aeval z (∏ g ∈ G, D g) * g =
      ∑ ν ∈ S, aeval z ((∏ g' ∈ G.erase g, D g') * Q g ν) * bS ν := by
    rw [← Finset.mul_prod_erase G _ hg, map_mul, mul_comm (aeval z (D g)), mul_assoc, hQ g hg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, mul_assoc]
  rw [h1]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have hdeg : ((∏ g' ∈ G.erase g, D g') * Q g ν).totalDegree ≤
      (G ×ˢ S).sup fun gb => ((∏ g' ∈ G.erase gb.1, D g') * Q gb.1 gb.2).totalDegree := by
    have hm : (g, ν) ∈ G ×ˢ S := Finset.mem_product.mpr ⟨hg, hν⟩
    have := Finset.le_sup (f := fun gb : B × ι' =>
      ((∏ g' ∈ G.erase gb.1, D g') * Q gb.1 gb.2).totalDegree) hm
    exact this
  have hmem := aeval_productsLe (K := k) hdeg z
  exact Finset.le_sup (f := fun ν => (productsLe k z _).map (LinearMap.mulLeft k (bS ν))) hν
    ⟨_, hmem, by rw [LinearMap.mulLeft_apply, mul_comm]⟩

end Lower

section Base

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

/-- The count for `I = ⨅ S` (mult.tex 450–452, in the form used here). -/
theorem base_lower (I : Ideal (MvPolynomial σ k)) (hI : I ≠ ⊤) {e : ℕ}
    (z : Fin e → MvPolynomial σ k ⧸ I) (hzs : ∀ i, z i ∈ Submodule.span k (Set.range (coord I)))
    (G : Finset (MvPolynomial σ k ⧸ I))
    (hG : ∀ m, productsLe k (coord I) m ≤ ⨆ g ∈ G, Submodule.span k {g} * productsLe k z m)
    (hnzd : ∀ h : MvPolynomial (Fin e) k, h ≠ 0 → ∀ a, aeval z h * a = 0 → a = 0)
    {ι : Type*} (M : Finset ι) (bM : ι → MvPolynomial σ k ⧸ I) {c : ℕ}
    (hM : ∀ μ ∈ M, bM μ ∈ productsLe k (coord I) c)
    (hGM : ∀ g ∈ G, ∃ D : MvPolynomial (Fin e) k, D ≠ 0 ∧ ∃ q : ι → MvPolynomial (Fin e) k,
      aeval z D * g = ∑ μ ∈ M, aeval z (q μ) * bM μ) :
    ∃ S' : Finset ι, deg I ≤ S'.card ∧
      ∀ n, S'.card * (n + e).choose e ≤ hilbert k (coord I) (n + c) := by
  classical
  have : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  set y := coord I with hy
  -- a maximal independent subfamily
  obtain ⟨S, hS, hSmax⟩ := (M.powerset.filter fun S => IndP (F := k) z S bM).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset M,
      fun p _ μ hμ => absurd hμ (Finset.notMem_empty μ)⟩⟩
  obtain ⟨hSM, hSind⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hSM
  have hgen : ∀ μ ∈ M, ∃ δ : MvPolynomial (Fin e) k, δ ≠ 0 ∧ ∃ r : ι → MvPolynomial (Fin e) k,
      aeval z δ * bM μ = ∑ ν ∈ S, aeval z (r ν) * bM ν := by
    intro μ hμ
    by_cases hμS : μ ∈ S
    · refine ⟨1, one_ne_zero, fun ν => if ν = μ then 1 else 0, ?_⟩
      simp [hμS]
    · have hnot : ¬ IndP (F := k) z (insert μ S) bM := by
        intro hi
        have := hSmax (insert μ S) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hμ hSM), hi⟩)
        rw [Finset.card_insert_of_notMem hμS] at this
        omega
      unfold IndP at hnot
      push Not at hnot
      obtain ⟨p, hp, ν, hν, hpν⟩ := hnot
      rw [Finset.sum_insert hμS] at hp
      have hpμ : p μ ≠ 0 := by
        intro hpμ
        apply hpν
        rw [hpμ, map_zero, zero_mul, zero_add] at hp
        rcases Finset.mem_insert.mp hν with rfl | hνS
        · exact hpμ
        · exact hSind p hp ν hνS
      refine ⟨p μ, hpμ, fun ν => -p ν, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_neg]
      ring
  have hGS := fun g hg => trans_comb z M bM S bM (hGM g hg) hgen
  obtain ⟨Δ, hΔ0, c₁, hΔg⟩ := common_den z G S bM hGS
  have hU : ∀ m, (productsLe k y m).map (LinearMap.mulLeft k (aeval z Δ)) ≤
      S.sup fun ν => (productsLe k z (m + c₁)).map (LinearMap.mulLeft k (bM ν)) := by
    intro m
    rintro _ ⟨x, hx, rfl⟩
    have hle : (⨆ g ∈ G, Submodule.span k {g} * productsLe k z m) ≤
        (S.sup fun ν => (productsLe k z (m + c₁)).map (LinearMap.mulLeft k (bM ν))).comap
          (LinearMap.mulLeft k (aeval z Δ)) := by
      refine iSup₂_le fun g hg => Submodule.mul_le.mpr fun a ha t ht => ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      exact rhs_mono' z S bM (by omega) (rhs_mul' z S bM (hΔg g hg) ht)
    exact hle (hG m hx)
  have hinj : Function.Injective (LinearMap.mulLeft k (aeval z Δ)) := by
    intro a b hab
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hab
    exact sub_eq_zero.mp (hnzd Δ hΔ0 _ (by rw [mul_sub, hab, sub_self]))
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have := hU 0 ⟨1, one_productsLe k y 0, rfl⟩
    rw [hSe, Finset.sup_empty, Submodule.mem_bot, LinearMap.mulLeft_apply, mul_one] at this
    exact one_ne_zero (hnzd Δ hΔ0 1 (by rw [this, zero_mul]))
  have hz1 : ∀ i, z i ∈ productsLe k y 1 := fun i => span_coord_le I (hzs i)
  have hb : ∀ ν ∈ S, bM ν ∈ productsLe k y c := fun ν hν => hM ν (hSM hν)
  have hcard : Nat.card (Fin e) = e := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨S, ?_, fun n => ?_⟩
  · refine deg_le_of_bounds (e := e) (r₁ := S.card) (r₂ := S.card) (c := c + c₁) hI hS1
      (fun n => ?_) (fun m => ?_)
    · rw [hilb_eq]
      have := hilbert_lower y z hz1 S bM (c := c + c₁)
        (fun ν hν => productsLe_mono y (Nat.le_add_right _ _) (hb ν hν)) hSind n
      rw [hcard] at this
      exact_mod_cast this
    · rw [hilb_eq]
      have h1 := hilbert_upper' y z S bM hinj hU m
      rw [hcard] at h1
      have h2 : (m + c₁ + e).choose e ≤ (m + (c + c₁) + e).choose e :=
        Nat.choose_le_choose _ (by omega)
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
  · have := hilbert_lower y z hz1 S bM hb hSind n
    rwa [hcard] at this

end Base

end

end A186
