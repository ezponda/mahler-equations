import Mathlib

/-!
# Run 192 · points of integral extensions

* `lift_point`: if `A` is integral over `C[s]` via `s ↦ z`, a point `p ∈ Kᵐ` of an
  algebraically closed field on which the relations of `z` vanish lifts to `ψ : A → K` with
  `ψ(z) = p` (lying over, then `IsAlgClosed.lift`).
* `finite_fiber`: if every coordinate is a root of a monic polynomial over `C[U]` modulo
  `J`, the `K`-points of `V(J)` with prescribed `U` form a finite set.
-/

noncomputable section

namespace A192

open MvPolynomial

section Lift

variable {C : Type*} [Field C] {K : Type*} [Field K] [IsAlgClosed K] [Algebra C K]
  {A : Type*} [CommRing A] [Algebra C A]

theorem lift_point {m : ℕ} (z : Fin m → A)
    (hint : ∀ a : A, (aeval z : MvPolynomial (Fin m) C →ₐ[C] A).toRingHom.IsIntegralElem a)
    (p : Fin m → K) (hp : ∀ f : MvPolynomial (Fin m) C, aeval z f = 0 → aeval p f = 0) :
    ∃ ψ : A →+* K, ∀ f : MvPolynomial (Fin m) C, ψ (aeval z f) = aeval p f := by
  classical
  set R0 := MvPolynomial (Fin m) C
  letI : Algebra R0 A := (aeval z : R0 →ₐ[C] A).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral R0 A := ⟨hint⟩
  set ev : R0 →+* K := (aeval p : R0 →ₐ[C] K).toRingHom with hev
  set P := RingHom.ker ev
  haveI : P.IsPrime := RingHom.ker_isPrime ev
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ (by
    intro f hf
    show ev f = 0
    have h0 : algebraMap R0 A f ∈ (⊥ : Ideal A) := Ideal.mem_comap.mp hf
    rw [Ideal.mem_bot] at h0
    exact hp f h0)
  have hQP' : Q.comap (algebraMap R0 A) = P := hQP
  set R1 := R0 ⧸ Q.comap (algebraMap R0 A)
  set S1 := A ⧸ Q
  haveI : IsDomain S1 := Ideal.Quotient.isDomain Q
  haveI : (Q.comap (algebraMap R0 A)).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain R1 := Ideal.Quotient.isDomain _
  have hker : Q.comap (algebraMap R0 A) ≤ RingHom.ker ev := hQP'.le
  set g1 : R1 →+* K := Ideal.Quotient.lift _ ev (fun a ha => RingHom.mem_ker.mp (hker ha)) with hg1
  have hg1inj : Function.Injective g1 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, hQP']
    exact ha
  letI : Algebra R1 K := g1.toAlgebra
  haveI : Module.IsTorsionFree R1 S1 :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree R1 K :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hg1inj
  have : Algebra.IsIntegral R1 S1 := inferInstance
  have : Algebra.IsAlgebraic R1 S1 := inferInstance
  let L : S1 →ₐ[R1] K := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), fun f => ?_⟩
  have h1 : Ideal.Quotient.mk Q (aeval z f) =
      algebraMap R1 S1 (Ideal.Quotient.mk _ f) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [h1, L.commutes]
  rfl

end Lift

section Fiber

variable {C : Type*} [Field C] {K : Type*} [Field K] [Algebra C K] {σ : Type*} [Fintype σ]

/-- Monic relations of the coordinates over `C[U]` modulo `J`. -/
def MonicOver {e : ℕ} (J : Ideal (MvPolynomial σ C)) (U : Fin e → MvPolynomial σ C) : Prop :=
  ∀ i, ∃ P : Polynomial (MvPolynomial (Fin e) C), P.Monic ∧
    Polynomial.eval₂ (aeval U : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom (X i) P ∈ J

lemma eval_monic_rel {e : ℕ} (U : Fin e → MvPolynomial σ C) (P : Polynomial (MvPolynomial (Fin e) C))
    (t : σ → K) (i : σ) :
    aeval t (Polynomial.eval₂ (aeval U : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom (X i) P) =
      (P.map (aeval fun j => aeval t (U j) : MvPolynomial (Fin e) C →ₐ[C] K).toRingHom).eval
        (t i) := by
  rw [Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ P (aeval U : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom
    (aeval t : MvPolynomial σ C →ₐ[C] K).toRingHom (X i)
  refine h.trans ?_
  congr 1
  · refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp
    · simp
  · simp

theorem finite_fiber [IsDomain K] {e : ℕ} (J : Ideal (MvPolynomial σ C)) (U : Fin e → MvPolynomial σ C)
    (hU : MonicOver J U) (c : Fin e → K) :
    {t : σ → K | (∀ f ∈ J, aeval t f = 0) ∧ ∀ j, aeval t (U j) = c j}.Finite := by
  classical
  choose P hPm hPJ using hU
  set Pc : σ → Polynomial K := fun i =>
    (P i).map (aeval c : MvPolynomial (Fin e) C →ₐ[C] K).toRingHom with hPc
  have hPc0 : ∀ i, Pc i ≠ 0 := fun i => ((hPm i).map _).ne_zero
  refine (Set.Finite.pi (t := fun i => {x : K | x ∈ (Pc i).roots})
    fun i => (Pc i).roots.finite_toSet).subset ?_
  rintro t ⟨htJ, htU⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies]
  intro i
  rw [Polynomial.mem_roots (hPc0 i)]
  have h := htJ _ (hPJ i)
  rw [eval_monic_rel] at h
  have hc : (fun j => aeval t (U j)) = c := funext htU
  rw [hc] at h
  exact h

end Fiber

end A192
