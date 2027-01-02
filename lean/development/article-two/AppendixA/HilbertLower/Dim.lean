import AppendixA.HilbertLower.Iso
import AppendixA.HilbertUpper.Base
import OAI.Algebra.Foundations.PolynomialCatenaryT

/-!
# Integrality over a Noether normalization and the dimension count (mult.tex 372–382)

For `A = C[x]/I` and `z` from `A173.noether` (the cover `C[y]_{≤m} ⊆ Σ_{g∈G} g·C[z]_{≤m}`), every element of
`A` is integral over `C[t]` (`t ↦ z`). For `I = ⨅ S` with `S` a finite set of primes of the same dimension
`d`: `#z = d`, and `z` stays algebraically independent modulo every `p ∈ S`. So `δ(z)` is a non-zero-divisor
in `A` for `δ ≠ 0`.
-/

namespace A186

open MvPolynomial A152 A158 A160 A163 A173 OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

noncomputable section

section Cover

variable {C : Type*} [Field C]

/-- A finite cover by `C[z]`-multiples makes every element integral over `C[t]`, `t ↦ z`. -/
lemma isIntegral_cover {B : Type*} [CommRing B] [Algebra C B] {ν : Type*} (y : ν → B)
    (hy : ∀ b : B, ∃ m, b ∈ productsLe C y m) {e : ℕ} (z : Fin e → B) (G : Finset B)
    (hG : ∀ m, productsLe C y m ≤ ⨆ g ∈ G, Submodule.span C {g} * productsLe C z m) (b : B) :
    (aeval z : MvPolynomial (Fin e) C →ₐ[C] B).toRingHom.IsIntegralElem b := by
  classical
  letI : Algebra (MvPolynomial (Fin e) C) B := (aeval z : MvPolynomial (Fin e) C →ₐ[C] B).toRingHom.toAlgebra
  haveI : IsScalarTower C (MvPolynomial (Fin e) C) B := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap C B c = aeval z (algebraMap C (MvPolynomial (Fin e) C) c)
    rw [AlgHom.commutes]
  have htop : Submodule.span (MvPolynomial (Fin e) C) (G : Set B) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨m, hm⟩ := hy b
    have hle : (⨆ g ∈ G, Submodule.span C {g} * productsLe C z m) ≤
        (Submodule.span (MvPolynomial (Fin e) C) (G : Set B)).restrictScalars C := by
      refine iSup₂_le fun g hg => Submodule.mul_le.mpr fun u hu w hw => ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [← map_restrict] at hw
      obtain ⟨q, -, rfl⟩ := hw
      have : c • g * (aeval z).toLinearMap q = (MvPolynomial.C c * q) • g := by
        rw [Algebra.smul_def (MvPolynomial.C c * q) g]
        show c • g * aeval z q = aeval z (MvPolynomial.C c * q) * g
        rw [map_mul, aeval_C, Algebra.smul_def]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hg)
    exact hle (hG m hm)
  have : Module.Finite (MvPolynomial (Fin e) C) B := ⟨⟨G, htop⟩⟩
  exact Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin e) C) b

lemma isIntegralElem_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) {x : S} (h : f.IsIntegralElem x) : (g.comp f).IsIntegralElem (g x) := by
  obtain ⟨P, hP, hPx⟩ := h
  exact ⟨P, hP, by rw [← Polynomial.hom_eval₂, hPx, map_zero]⟩

end Cover

section Dims

variable {C : Type*} [Field C] {σ : Type*} [Fintype σ]

lemma dim_mvPolynomial_fin (e : ℕ) : ringKrullDim (MvPolynomial (Fin e) C) = e := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

/-- `C[t] → C[x]/p`, `t ↦ ẑ`. -/
abbrev phiP {e : ℕ} (zh : Fin e → MvPolynomial σ C) (p : Ideal (MvPolynomial σ C)) :
    MvPolynomial (Fin e) C →+* MvPolynomial σ C ⧸ p :=
  (Ideal.Quotient.mk p).comp (aeval zh : MvPolynomial (Fin e) C →ₐ[C] MvPolynomial σ C).toRingHom

lemma dim_eq_of_integral {e : ℕ} (zh : Fin e → MvPolynomial σ C) (p : Ideal (MvPolynomial σ C))
    (hp : p ≠ ⊤) (hint : ∀ x : MvPolynomial σ C ⧸ p, (phiP zh p).IsIntegralElem x) :
    ringKrullDim (MvPolynomial σ C ⧸ p) =
      ringKrullDim (MvPolynomial (Fin e) C ⧸ RingHom.ker (phiP zh p)) := by
  let _ : Algebra (MvPolynomial (Fin e) C ⧸ RingHom.ker (phiP zh p)) (MvPolynomial σ C ⧸ p) :=
    (RingHom.kerLift (phiP zh p)).toAlgebra
  have : Nontrivial (MvPolynomial σ C ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp
  have : Nontrivial (MvPolynomial (Fin e) C ⧸ RingHom.ker (phiP zh p)) :=
    Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
  have hcomp : (RingHom.kerLift (phiP zh p)).comp (Ideal.Quotient.mk _) = phiP zh p := by
    ext x
    · simp [RingHom.kerLift_mk]
    · simp [RingHom.kerLift_mk]
  haveI : Algebra.IsIntegral (MvPolynomial (Fin e) C ⧸ RingHom.ker (phiP zh p))
      (MvPolynomial σ C ⧸ p) := ⟨fun x => by
    obtain ⟨P, hP, hPx⟩ := hint x
    refine ⟨P.map (Ideal.Quotient.mk _), hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    show P.eval₂ ((RingHom.kerLift (phiP zh p)).comp (Ideal.Quotient.mk _)) x = 0
    rw [hcomp, hPx]⟩
  exact OAI.Algebra.Foundations.PolynomialCatenaryT.PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective
    (RingHom.kerLift_injective _)

/-- Integrality passes to `C[x]/p` for `p ⊇ I`. -/
lemma integral_mod {I p : Ideal (MvPolynomial σ C)} (hIp : I ≤ p) {e : ℕ}
    (zh : Fin e → MvPolynomial σ C)
    (hint : ∀ a : MvPolynomial σ C ⧸ I,
      (aeval fun j => Ideal.Quotient.mk I (zh j) :
        MvPolynomial (Fin e) C →ₐ[C] _).toRingHom.IsIntegralElem a)
    (x : MvPolynomial σ C ⧸ p) : (phiP zh p).IsIntegralElem x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 := isIntegralElem_comp _ (Ideal.Quotient.factor hIp) (hint (Ideal.Quotient.mk I r))
  have h2 : (Ideal.Quotient.factor hIp).comp
      (aeval fun j => Ideal.Quotient.mk I (zh j) : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom =
        phiP zh p := by
    ext x
    · show Ideal.Quotient.factor hIp (aeval (fun j => Ideal.Quotient.mk I (zh j))
        (MvPolynomial.C x)) = Ideal.Quotient.mk p (aeval zh (MvPolynomial.C x))
      rw [aeval_C, aeval_C, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.factor_mk]
    · simp
  rw [h2, Ideal.Quotient.factor_mk] at h1
  exact h1

variable {S : Finset (Ideal (MvPolynomial σ C))}

/-- mult.tex 372–382: `#z = d`, and `z` is algebraically independent modulo every `p ∈ S`. -/
theorem dims (hSp : ∀ p ∈ S, p.IsPrime) (hne : S.Nonempty) {d : ℕ} (hd : ∀ p ∈ S, dim p = d)
    {e : ℕ} (zh : Fin e → MvPolynomial σ C)
    (hz : AlgebraicIndependent C fun j => Ideal.Quotient.mk (S.inf id) (zh j))
    (hint : ∀ a : MvPolynomial σ C ⧸ S.inf id,
      (aeval fun j => Ideal.Quotient.mk (S.inf id) (zh j) :
        MvPolynomial (Fin e) C →ₐ[C] _).toRingHom.IsIntegralElem a) :
    e = d ∧ ∀ p ∈ S, ∀ h : MvPolynomial (Fin e) C, aeval zh h ∈ p → h = 0 := by
  classical
  set I := S.inf id with hI
  have hmkz : ∀ h : MvPolynomial (Fin e) C,
      aeval (fun j => Ideal.Quotient.mk I (zh j)) h = Ideal.Quotient.mk I (aeval zh h) := by
    intro h
    have := congrArg (fun φ => φ h) (MvPolynomial.comp_aeval (R := C) zh (Ideal.Quotient.mkₐ C I))
    simpa using this.symm
  have hIp : ∀ p ∈ S, I ≤ p := fun p hp => Finset.inf_le (f := id) hp
  have hintp : ∀ p ∈ S, ∀ x : MvPolynomial σ C ⧸ p, (phiP zh p).IsIntegralElem x :=
    fun p hp => integral_mod (hIp p hp) zh hint
  have hdimq : ∀ p ∈ S, ringKrullDim (MvPolynomial σ C ⧸ p) =
      ringKrullDim (MvPolynomial (Fin e) C ⧸ RingHom.ker (phiP zh p)) :=
    fun p hp => dim_eq_of_integral zh p (hSp p hp).ne_top (hintp p hp)
  have hbot : ringKrullDim (MvPolynomial (Fin e) C ⧸ (⊥ : Ideal (MvPolynomial (Fin e) C))) = e := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), dim_mvPolynomial_fin]
  -- some `q_p` vanishes
  obtain ⟨p₀, hp₀, hq₀⟩ : ∃ p ∈ S, RingHom.ker (phiP zh p) ≤ ⊥ := by
    refine (Ideal.IsPrime.inf_le' Ideal.isPrime_bot).mp ?_
    intro h hh
    rw [Submodule.mem_bot]
    refine algebraicIndependent_iff_injective_aeval.mp hz ?_
    rw [map_zero, hmkz, Ideal.Quotient.eq_zero_iff_mem, hI, Submodule.mem_finsetInf]
    intro p hp
    have := (Submodule.mem_finsetInf.mp hh) p hp
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hed : (e : WithBot ℕ∞) = d := by
    rw [← hd p₀ hp₀, dim, hdimq p₀ hp₀, le_bot_iff.mp hq₀, hbot]
  have hed' : e = d := by exact_mod_cast hed
  refine ⟨hed', fun p hp h hh => ?_⟩
  by_contra h0
  have hne' : (⊥ : Ideal (MvPolynomial (Fin e) C)) < RingHom.ker (phiP zh p) := by
    refine lt_of_le_of_ne bot_le fun heq => h0 ?_
    have : h ∈ RingHom.ker (phiP zh p) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hh
    rw [← heq] at this
    exact (Submodule.mem_bot _).mp this
  have h1 := dim_succ_le_of_lt (Q := ⊥) hne'
  rw [hbot, ← hdimq p hp, ← dim, hd p hp, ← hed] at h1
  have h3 : e + 1 ≤ e := by exact_mod_cast h1
  omega

/-- `δ(z)` is a non-zero-divisor of `C[x]/⨅S` for `δ ≠ 0`. -/
lemma nzd_of_dims (hSp : ∀ p ∈ S, p.IsPrime) {e : ℕ} (zh : Fin e → MvPolynomial σ C)
    (hind : ∀ p ∈ S, ∀ h : MvPolynomial (Fin e) C, aeval zh h ∈ p → h = 0)
    {h : MvPolynomial (Fin e) C} (hh : h ≠ 0) (r : MvPolynomial σ C) (hr : aeval zh h * r ∈ S.inf id) :
    r ∈ S.inf id := by
  rw [Submodule.mem_finsetInf] at hr ⊢
  intro p hp
  rcases (hSp p hp).mem_or_mem (hr p hp) with h1 | h1
  · exact absurd (hind p hp h h1) hh
  · exact h1

end Dims

end

end A186
