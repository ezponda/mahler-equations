import CandidateI.Thin.ArithBox

/-!
# The box of cofactors of Lemma `shortmultiple` (Article I-R9)

Printed (construction step of the proof of Lemma `transfer`): `V` ranges over the polynomials of
total degree `≤ D = 2d - deg R_0` whose coefficients have coordinates in `[0, b]` in an integral
basis `ω` of `𝓞_E`; there are `(b+1)^m` of them, `m = e binom(t + D, t)`.

* `option_split`, `symMono`, `symMono_injective`: the monomials of degree `≤ D` in `t` variables
  are `Sym (Option σ) D` (stars and bars), injectively.
* `box_exists`: for every `D ≤ D_max` and `b`, an injective `V : [0,b]^m → E[Y]`,
  `m = e binom(|σ|+D, D)`, of total degree `≤ D`, with integral coefficients of house `≤ K_b b`,
  support of size `≤ binom(|σ|+D, D)`, and values `‖V(ξ)‖ ≤ K_b b` at a fixed point `ξ`;
  `K_b` depends on `E`, `ψ`, `ξ`, `D_max` only.
-/

set_option autoImplicit false
open Real Finset NumberField Module

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

theorem option_split {σ : Type*} (s : Multiset (Option σ)) :
    s = (s.filterMap id).map some + Multiset.replicate (s.count none) none := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none (f := id) none s rfl, Multiset.count_cons_self,
        Multiset.replicate_succ, Multiset.add_cons, ← ih]
    | some i =>
      rw [Multiset.filterMap_cons_some id (some i) s rfl,
        Multiset.count_cons_of_ne (by simp) s, Multiset.map_cons, Multiset.cons_add, ← ih]

/-- The monomial of `s ∈ Sym (Option σ) D`. -/
def symMono {σ : Type*} (D : ℕ) (s : Sym (Option σ) D) : σ →₀ ℕ :=
  Multiset.toFinsupp ((s : Multiset (Option σ)).filterMap id)

theorem symMono_injective {σ : Type*} (D : ℕ) : Function.Injective (symMono (σ := σ) D) := by
  intro s t h
  have h1 : (s : Multiset (Option σ)).filterMap id = (t : Multiset (Option σ)).filterMap id :=
    Multiset.toFinsupp.injective h
  have hs := option_split (s : Multiset (Option σ))
  have ht := option_split (t : Multiset (Option σ))
  have cs : Multiset.card (s : Multiset (Option σ)) = D := s.2
  have ct : Multiset.card (t : Multiset (Option σ)) = D := t.2
  have hcs := congrArg Multiset.card hs
  have hct := congrArg Multiset.card ht
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, cs] at hcs
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, ct] at hct
  have hn : (s : Multiset (Option σ)).count none = (t : Multiset (Option σ)).count none := by
    rw [h1] at hcs
    omega
  apply Sym.coe_injective
  rw [hs, ht, h1, hn]

theorem symMono_degree {σ : Type*} (D : ℕ) (s : Sym (Option σ) D) :
    ((symMono D s).sum fun _ e => e) ≤ D := by
  have h := Multiset.toFinsupp_sum_eq ((s : Multiset (Option σ)).filterMap id)
  have h2 : Multiset.card ((s : Multiset (Option σ)).filterMap id) ≤ D :=
    (CandidateI.Thin.Comp.card_filterMap_le _ _).trans_eq s.2
  change (((s : Multiset (Option σ)).filterMap id).toFinsupp.sum fun _ => id) ≤ D
  rw [h]
  exact h2

/-- **The box of cofactors.** -/
theorem box_exists (E : Type*) [Field E] [NumberField E] {F : Type*} [NormedField F]
    (ψ : E →+* F) {σ : Type*} [Fintype σ] (ξ : σ → F) (Dmax : ℕ) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ D ≤ Dmax, ∀ b : ℕ,
      ∃ Vbox : (Fin (finrank ℚ E * (Fintype.card σ + D).choose D) → Fin (b + 1)) →
          MvPolynomial σ E,
        Function.Injective Vbox ∧
        (∀ z, ‖MvPolynomial.eval₂Hom ψ ξ (Vbox z)‖ ≤ Kb * b) ∧
        (∀ z, (Vbox z).totalDegree ≤ D) ∧
        (∀ z mm, IsIntegral ℤ ((Vbox z).coeff mm) ∧ house ((Vbox z).coeff mm) ≤ Kb * b) ∧
        (∀ z, (Vbox z).support.card ≤ (Fintype.card σ + D).choose D) := by
  set e := finrank ℚ E with he
  set ω : (E →+* ℂ) → E := ⇑((integralBasis E).reindex (equivReindex E).symm) with hω
  have hωint : ∀ k, IsIntegral ℤ (ω k) := by
    intro k
    rw [hω, Basis.reindex_apply, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  set Ω : ℝ := ∑ k, ‖ψ (ω k)‖ with hΩ
  set Hω : ℝ := ∑ k, house (ω k) with hHω
  set Ξ : ℝ := 1 + ∑ i, ‖ξ i‖ with hΞ
  have hΩ0 : 0 ≤ Ω := sum_nonneg fun _ _ => norm_nonneg _
  have hHω0 : 0 ≤ Hω := sum_nonneg fun _ _ => house_nonneg _
  have hΞ1 : 1 ≤ Ξ := by
    have : 0 ≤ ∑ i, ‖ξ i‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set Kb : ℝ := ((Fintype.card σ + Dmax).choose Dmax : ℝ) * Ω * Ξ ^ Dmax + Hω with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨Kb, hKb0, ?_⟩
  intro D hD b
  have hcard : Fintype.card (Sym (Option σ) D × (E →+* ℂ)) =
      e * (Fintype.card σ + D).choose D := by
    rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_option,
      NumberField.Embeddings.card, show Fintype.card σ + 1 + D - 1 = Fintype.card σ + D by omega,
      mul_comm]
  set idx : Sym (Option σ) D × (E →+* ℂ) ≃ Fin (e * (Fintype.card σ + D).choose D) :=
    Fintype.equivFinOfCardEq hcard with hidx
  let cf : (Fin (e * (Fintype.card σ + D).choose D) → Fin (b + 1)) →
      Sym (Option σ) D × (E →+* ℂ) → E := fun z p => ((z (idx p) : ℕ) : E) * ω p.2
  let Vbox : (Fin (e * (Fintype.card σ + D).choose D) → Fin (b + 1)) → MvPolynomial σ E :=
    fun z => ∑ p, MvPolynomial.monomial (symMono D p.1) (cf z p)
  have hcoef : ∀ z (s : Sym (Option σ) D), (Vbox z).coeff (symMono D s) = ∑ k, cf z (s, k) := by
    intro z s
    simp only [Vbox, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      (symMono_injective D).eq_iff]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp [hs']
    · simp
  have hcoef0 : ∀ z mm, (∀ s, symMono D s ≠ mm) → (Vbox z).coeff mm = 0 := by
    intro z mm h
    simp only [Vbox, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun p _ => by simp [h p.1]
  have hsupp : ∀ z, ∀ mm ∈ (Vbox z).support, ∃ s, symMono D s = mm := by
    intro z mm hmm
    by_contra h
    push Not at h
    exact (MvPolynomial.mem_support_iff.mp hmm) (hcoef0 z mm h)
  have hhouse : ∀ z (s : Sym (Option σ) D), IsIntegral ℤ (∑ k, cf z (s, k)) ∧
      house (∑ k, cf z (s, k)) ≤ Hω * b := by
    intro z s
    refine ⟨IsIntegral.sum _ fun k _ => (isIntegral_natCast _).mul (hωint k), ?_⟩
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [hHω, sum_mul]
    refine sum_le_sum fun k _ => ?_
    change house (((z (idx (s, k)) : ℕ) : E) * ω k) ≤ house (ω k) * b
    rw [house_nat_mul]
    have hz : ((z (idx (s, k)) : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.mp (z _).2
    nlinarith [house_nonneg (ω k)]
  refine ⟨Vbox, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    intro z z' h
    funext i
    obtain ⟨⟨s, k⟩, rfl⟩ := idx.surjective i
    have h1 := congrArg (fun f : MvPolynomial σ E => f.coeff (symMono D s)) h
    simp only [hcoef] at h1
    have hli := ((integralBasis E).reindex (equivReindex E).symm).linearIndependent
    have h3 := Fintype.linearIndependent_iff.mp hli
      (fun k' => ((z (idx (s, k')) : ℕ) : ℚ) - ((z' (idx (s, k')) : ℕ) : ℚ)) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        refine sub_eq_zero.mpr ?_
        have e1 : ∀ (w : Fin (e * (Fintype.card σ + D).choose D) → Fin (b + 1)),
            ∑ k', ((w (idx (s, k')) : ℕ) : ℚ) •
              ((integralBasis E).reindex (equivReindex E).symm) k' = ∑ k', cf w (s, k') := by
          intro w
          refine sum_congr rfl fun k' _ => ?_
          rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
        rw [e1, e1]
        exact h1) k
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h3)
  · -- the values at `ξ`
    intro z
    simp only [Vbox, map_sum, MvPolynomial.eval₂Hom_monomial]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p : Sym (Option σ) D × (E →+* ℂ),
        ‖ψ (cf z p) * (symMono D p.1).prod fun i k => ξ i ^ k‖ ≤
          (b : ℝ) * ‖ψ (ω p.2)‖ * Ξ ^ Dmax := by
      intro p
      rw [norm_mul]
      have h1 : ‖ψ (cf z p)‖ ≤ (b : ℝ) * ‖ψ (ω p.2)‖ := by
        change ‖ψ (((z (idx p) : ℕ) : E) * ω p.2)‖ ≤ _
        rw [map_mul, map_natCast, norm_mul]
        have hz : ((z (idx p) : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.mp (z _).2
        have hn : ‖((z (idx p) : ℕ) : F)‖ ≤ ((z (idx p) : ℕ) : ℝ) := by
          have := Nat.norm_cast_le (α := F) (z (idx p) : ℕ)
          rwa [norm_one, mul_one] at this
        exact mul_le_mul_of_nonneg_right (hn.trans hz) (norm_nonneg _)
      have h2 : ‖(symMono D p.1).prod fun i k => ξ i ^ k‖ ≤ Ξ ^ Dmax := by
        unfold Finsupp.prod
        rw [norm_prod]
        calc ∏ i ∈ (symMono D p.1).support, ‖ξ i ^ (symMono D p.1) i‖
            ≤ ∏ i ∈ (symMono D p.1).support, Ξ ^ (symMono D p.1) i := by
              refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [norm_pow]
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
              have : ‖ξ i‖ ≤ ∑ j, ‖ξ j‖ :=
                single_le_sum (f := fun j => ‖ξ j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
              linarith
          _ = Ξ ^ ((symMono D p.1).sum fun _ e => e) := by
              rw [prod_pow_eq_pow_sum]
              rfl
          _ ≤ Ξ ^ Dmax := pow_le_pow_right₀ hΞ1 ((symMono_degree D p.1).trans hD)
      calc ‖ψ (cf z p)‖ * ‖(symMono D p.1).prod fun i k => ξ i ^ k‖
          ≤ ((b : ℝ) * ‖ψ (ω p.2)‖) * Ξ ^ Dmax :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine (sum_le_sum fun p _ => hterm p).trans ?_
    rw [← sum_mul, ← mul_sum, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + D - 1 = Fintype.card σ + D by omega]
    have hch : ((Fintype.card σ + D).choose D : ℝ) ≤ ((Fintype.card σ + Dmax).choose Dmax : ℝ) := by
      have h1 : (Fintype.card σ + D).choose D = (Fintype.card σ + D).choose (Fintype.card σ) :=
        (Nat.choose_symm_add).symm
      have h2 : (Fintype.card σ + Dmax).choose Dmax =
          (Fintype.card σ + Dmax).choose (Fintype.card σ) := (Nat.choose_symm_add).symm
      rw [h1, h2]
      exact_mod_cast Nat.choose_le_choose _ (by omega)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hΞD : (0 : ℝ) ≤ Ξ ^ Dmax := by positivity
    calc (b : ℝ) * (((Fintype.card σ + D).choose D : ℝ) * Ω) * Ξ ^ Dmax
        ≤ (b : ℝ) * (((Fintype.card σ + Dmax).choose Dmax : ℝ) * Ω) * Ξ ^ Dmax := by
          gcongr
      _ ≤ Kb * b := by
          rw [hKb]
          nlinarith [mul_nonneg hb0 hHω0]
  · -- total degree
    intro z
    refine Finset.sup_le fun mm hmm => ?_
    obtain ⟨s, rfl⟩ := hsupp z mm hmm
    exact symMono_degree D s
  · -- integral coefficients and houses
    intro z mm
    by_cases h : ∃ s, symMono D s = mm
    · obtain ⟨s, rfl⟩ := h
      rw [hcoef]
      obtain ⟨hi, hh⟩ := hhouse z s
      refine ⟨hi, hh.trans ?_⟩
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have : Hω ≤ Kb := by rw [hKb]; exact le_add_of_nonneg_left (by positivity)
      exact mul_le_mul_of_nonneg_right this hb0
    · push Not at h
      have h0 : house (0 : E) = 0 := by unfold house; simp
      rw [hcoef0 z mm h, h0]
      exact ⟨isIntegral_zero, mul_nonneg hKb0 (Nat.cast_nonneg _)⟩
  · -- size of the support
    intro z
    calc (Vbox z).support.card ≤ (univ.image (symMono (σ := σ) D)).card := by
          refine card_le_card fun mm hmm => ?_
          obtain ⟨s, rfl⟩ := hsupp z mm hmm
          exact mem_image_of_mem _ (mem_univ s)
      _ ≤ (univ : Finset (Sym (Option σ) D)).card := card_image_le
      _ = (Fintype.card σ + D).choose D := by
          rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_option,
            show Fintype.card σ + 1 + D - 1 = Fintype.card σ + D by omega]

end

end CandidateI.Thin.Arith
