import CandidateII.Mixed.ConstZero

/-!
# Lemma `mixed:diffgen` at level zero (Article II, Lemma 5.10)

`const_relation_false` removes the normalization of `const_relation_monic`;
`const_zero_generic` is the independence over `Ω` of the level-zero Witt coordinates of the
constant system.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Polynomial II131 II140 II155 II106

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l] [Algebra (ZMod l) 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]
variable (w : Setup 𝕜 q) {M : Type} [Fintype M] (m : M → ℕ) {r : ℕ} (a b : Fin r → 𝕜)

/-- The relation of Lemma 5.9 is impossible on the constant system. -/
theorem const_relation_false (unitq : (q : 𝕜) ≠ 0)
    (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (R : M × Fin r → (O 𝕜)[X]) (add : ∀ i, AdditiveEval (R i)) (nz : ∃ i, R i ≠ 0) (lam mu : O 𝕜)
    (axis : ∀ i, (R i).comp (block l (w.world.c (a i.2)) (w.world.c (b i.2))) +
        nextComp (fun _ => 1) cpar R i = (block l lam mu).comp ((R i).map w.σ.toRingHom))
    (Y : M × Fin r → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c (a i.2))
      (inc 𝕜 ∘ fun i => w.world.c (b i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i))
    (s : O 𝕜) (hs : ∑ i, (R i).eval₂ (inc 𝕜) (ps 𝕜 (Y i)) = inc 𝕜 s) : False := by
  classical
  obtain ⟨i0, h0, top⟩ := Finset.exists_max_image (Finset.univ.filter fun i => R i ≠ 0)
    (fun i => i.2.val) (nz.imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have R0 := (Finset.mem_filter.mp h0).2
  have ld : (R i0).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr R0
  set κ := (R i0).leadingCoeff⁻¹ with hκ
  have κ0 : κ ≠ 0 := inv_ne_zero ld
  have sκ0 : w.σ κ ≠ 0 := (map_ne_zero w.σ).mpr κ0
  refine const_relation_monic w m a b unitq minj mq mc ha hb (fun i => C κ * R i) ?_
    (κ * lam * (w.σ κ)⁻¹) (κ * mu * ((w.σ κ)⁻¹) ^ l) ?_ i0 ?_ ?_ Y sol (κ * s) ?_
  · intro i x y
    simp only [eval_mul, eval_C, add i x y, mul_add]
  · intro i
    have h := congrArg (fun P => C κ * P) (axis i)
    simp only [mul_add] at h
    have e1 : nextComp (fun _ => (1 : O 𝕜)) cpar (fun i => C κ * R i) i =
        C κ * nextComp (fun _ => 1) cpar R i := by
      simp only [nextComp, mul_comp, C_comp, Finset.mul_sum]
    have e2 : (C κ * R i).map w.σ.toRingHom = C (w.σ κ) * (R i).map w.σ.toRingHom := by
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    rw [e1, e2, mul_comp, C_comp, h]
    simp only [block, add_comp, mul_comp, C_comp, X_comp, pow_comp, mul_add, mul_pow]
    have e3 : (C (κ * lam * (w.σ κ)⁻¹) * (C (w.σ κ) * (R i).map w.σ.toRingHom) : (O 𝕜)[X]) =
        C κ * (C lam * (R i).map w.σ.toRingHom) := by
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel_right₀ sκ0]
    have e4 : (C (κ * mu * (w.σ κ)⁻¹ ^ l) * (C (w.σ κ) ^ l * (R i).map w.σ.toRingHom ^ l) :
        (O 𝕜)[X]) = C κ * (C mu * (R i).map w.σ.toRingHom ^ l) := by
      rw [← mul_assoc, ← mul_assoc, ← C_pow, ← C_mul, ← C_mul, inv_pow,
        inv_mul_cancel_right₀ (pow_ne_zero _ sκ0)]
    rw [e3, e4]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hκ, inv_mul_cancel₀ ld]
  · rw [nextComp_eq]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 := (cpar_some (Finset.mem_filter.mp hk).2).2
    have hk0 : R k = 0 := by
      by_contra hne
      have := top k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      omega
    rw [hk0, mul_zero, zero_comp]
  · simp only [eval₂_mul, eval₂_C]
    rw [← Finset.mul_sum, hs, map_mul]

/-- **Lemma `mixed:diffgen` at level zero.** -/
theorem const_zero_generic (unitq : (q : 𝕜) ≠ 0)
    (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (Y : M × Fin r → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c (a i.2))
      (inc 𝕜 ∘ fun i => w.world.c (b i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i)) :
    Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜) (fun i => ps 𝕜 (Y i))) := by
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push Not at hne
  obtain ⟨P, hP, P0⟩ := hne
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  obtain ⟨R, add, ⟨i, hi⟩, ⟨s, hs⟩, lam, mu, -, law⟩ :=
    relation_of_dependence (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm)
      (fun i : M × Fin r => w.world.c (a i.2)) (fun i => w.world.c (b i.2)) (fun _ => 1) cpar
      (fun i => i.2.val) (fun i j h => by have := (cpar_some h).2; omega)
      (fun i => cn (ha _)) (fun i => cn (hb _)) _ (cfree w m) sol ⟨P, P0, hP⟩
  exact const_relation_false w m a b unitq minj mq mc ha hb R add
    ⟨i, fun h => hi (by rw [h, coeff_zero])⟩ lam mu
    (axisPoly w.σ _ _ _ cpar cpar_self R add lam mu law) Y sol s hs

end CandidateII.Mixed
