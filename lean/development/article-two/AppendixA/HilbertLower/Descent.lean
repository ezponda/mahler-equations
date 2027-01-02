import AppendixA.HilbertLower.Fiber
import AppendixA.HilbertUpper.Algebra

/-!
# Descent of the interpolation from `F ⊇ Frac C[t]` to `C[z]` (mult.tex 450–452, in the form used here)

A `K`-linear retraction `π : F → K`, applied to coefficients, maps `I_F = I_K·F[x]` into `I_K`. Clearing
denominators and substituting `t ↦ ẑ` then gives: if `ρ(f₀) ≡ g mod I_F` with `deg g ≤ c`, there are
`D ∈ C[t] ∖ 0` and `g' ∈ C[t][x]` of degree `≤ c` with `D(ẑ)·f₀ ≡ g'(ẑ, x) mod I`.
-/

namespace A186

open MvPolynomial

noncomputable section

section Retract

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] {σ : Type*}

/-- A `K`-linear map `F → K` applied to coefficients. -/
def piC (π : F →ₗ[K] K) (p : MvPolynomial σ F) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π (map_zero π) (AddMonoidAlgebra.coeff p))

lemma coeff_piC (π : F →ₗ[K] K) (p : MvPolynomial σ F) (m : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (piC π p) m = π (AddMonoidAlgebra.coeff p m) := rfl

lemma piC_add (π : F →ₗ[K] K) (p q : MvPolynomial σ F) : piC π (p + q) = piC π p + piC π q :=
  MvPolynomial.ext _ _ fun m => by
    simp only [coeff_piC, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

lemma piC_sub (π : F →ₗ[K] K) (p q : MvPolynomial σ F) : piC π (p - q) = piC π p - piC π q :=
  MvPolynomial.ext _ _ fun m => by
    simp only [coeff_piC, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub]

lemma piC_zero (π : F →ₗ[K] K) : piC π (0 : MvPolynomial σ F) = 0 :=
  MvPolynomial.ext _ _ fun m => by
    simp only [coeff_piC, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

variable {π : F →ₗ[K] K} (hπ : ∀ x, π (algebraMap K F x) = x)
include hπ

lemma piC_mul_map (p : MvPolynomial σ F) (w : MvPolynomial σ K) :
    piC π (p * map (algebraMap K F) w) = piC π p * w := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_piC, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_piC, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma piC_map (w : MvPolynomial σ K) : piC π (map (algebraMap K F) w) = w :=
  MvPolynomial.ext _ _ fun m => by rw [coeff_piC, coeff_map, hπ]

lemma piC_mem {J : Ideal (MvPolynomial σ K)} {x : MvPolynomial σ F}
    (hx : x ∈ J.map (map (algebraMap K F))) : piC π x ∈ J := by
  have key : ∀ c, piC π (c * x) ∈ J := by
    refine Submodule.span_induction (p := fun x _ => ∀ c, piC π (c * x) ∈ J) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, hw, rfl⟩ c
      rw [piC_mul_map hπ]
      exact J.mul_mem_left _ hw
    · intro c
      rw [mul_zero, piC_zero]
      exact J.zero_mem
    · intro x y _ _ hx hy c
      rw [mul_add, piC_add]
      exact add_mem (hx c) (hy c)
    · intro a x _ hx c
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (c * a)
  simpa using key 1

omit hπ in
lemma totalDegree_piC (p : MvPolynomial σ F) : (piC π p).totalDegree ≤ p.totalDegree := by
  unfold piC totalDegree
  exact Finset.sup_mono (Finsupp.support_mapRange (hf := map_zero π))

end Retract

section Clear

variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K] {σ : Type*}

lemma clear_mem {J : Ideal (MvPolynomial σ A)} {x : MvPolynomial σ K}
    (hx : x ∈ J.map (map (algebraMap A K))) :
    ∃ D : A, D ≠ 0 ∧ ∃ y ∈ J, map (algebraMap A K) y = C (algebraMap A K D) * x := by
  classical
  refine Submodule.span_induction (p := fun x _ => ∃ D : A, D ≠ 0 ∧ ∃ y ∈ J,
    map (algebraMap A K) y = C (algebraMap A K D) * x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨1, one_ne_zero, w, hw, by rw [map_one, C_1, one_mul]⟩
  · exact ⟨1, one_ne_zero, 0, J.zero_mem, by rw [map_zero, mul_zero]⟩
  · rintro x y _ _ ⟨D₁, hD₁, y₁, hy₁, e₁⟩ ⟨D₂, hD₂, y₂, hy₂, e₂⟩
    refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, C D₂ * y₁ + C D₁ * y₂,
      add_mem (J.mul_mem_left _ hy₁) (J.mul_mem_left _ hy₂), ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, e₁, e₂, map_mul, C_mul]
    ring
  · rintro a x _ ⟨D, hD, y, hy, e⟩
    obtain ⟨Da, hDa, hq⟩ := A173.clear (A := A) ({()} : Finset Unit) (fun _ => a)
    obtain ⟨q, hq⟩ := hq () (Finset.mem_singleton_self _)
    refine ⟨Da * D, mul_ne_zero hDa hD, q * y, J.mul_mem_left _ hy, ?_⟩
    rw [map_mul, hq, e, map_mul, C_mul, smul_eq_mul]
    ring

end Clear

section Descent

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ] {e : ℕ}
  {K : Type*} [Field K] [Algebra (MvPolynomial (Fin e) k) K] [IsFractionRing (MvPolynomial (Fin e) k) K]
  {F : Type*} [Field F] [Algebra K F]

/-- mult.tex 450–452 (in the form used here): descent of `F[x] = F[x]_{≤c} + I_F` to `C[z]`. -/
theorem descent (zh : Fin e → MvPolynomial σ k) (I : Ideal (MvPolynomial σ k)) {c : ℕ}
    (f₀ : MvPolynomial σ k)
    (hF : ∃ g : MvPolynomial σ F, g.totalDegree ≤ c ∧
      rho ((algebraMap K F).comp (algebraMap (MvPolynomial (Fin e) k) K)) f₀ - g ∈
        Ideal.span (rho ((algebraMap K F).comp (algebraMap (MvPolynomial (Fin e) k) K)) ''
          (I : Set (MvPolynomial σ k)) ∪
          Set.range (ell ((algebraMap K F).comp (algebraMap (MvPolynomial (Fin e) k) K)) zh))) :
    ∃ D : MvPolynomial (Fin e) k, D ≠ 0 ∧ ∃ g' : MvPolynomial σ (MvPolynomial (Fin e) k),
      g'.totalDegree ≤ c ∧
        aeval zh D * f₀ - eval₂ (aeval zh : MvPolynomial (Fin e) k →ₐ[k] _).toRingHom X g' ∈ I := by
  classical
  set Ae := MvPolynomial (Fin e) k
  set ιA := algebraMap Ae K with hιA
  set ιF := algebraMap K F with hιF
  set ι := ιF.comp ιA with hι
  set ρ0 : MvPolynomial σ k →+* MvPolynomial σ Ae := map (algebraMap k Ae) with hρ0
  set ell0 : Fin e → MvPolynomial σ Ae := fun j => ρ0 (zh j) - C (X j) with hell0
  set I0 := Ideal.span (ρ0 '' (I : Set (MvPolynomial σ k)) ∪ Set.range ell0) with hI0
  set IK := I0.map (map ιA : MvPolynomial σ Ae →+* MvPolynomial σ K) with hIK
  set IF := IK.map (map ιF : MvPolynomial σ K →+* MvPolynomial σ F) with hIF
  have hrho : ∀ f, rho ι f = map ιF (map ιA (ρ0 f)) := by
    intro f
    rw [hρ0, map_map, map_map, hι, rho, RingHom.comp_assoc]
  have hell : ∀ j, ell ι zh j = map ιF (map ιA (ell0 j)) := by
    intro j
    simp only [ell, hell0, map_sub, map_C, hrho]
    rfl
  have hspan : Ideal.span (rho ι '' (I : Set (MvPolynomial σ k)) ∪ Set.range (ell ι zh)) ≤ IF := by
    rw [Ideal.span_le]
    rintro _ (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
    · rw [hrho]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)))
    · rw [hell]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
  obtain ⟨g, hg, hmem⟩ := hF
  -- the retraction
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K F)
    (LinearMap.ker_eq_bot.mpr (algebraMap K F).injective)
  have hπ' : ∀ x, π (algebraMap K F x) = x := fun x => by
    have := congrArg (fun φ : K →ₗ[K] K => φ x) hπ
    simpa using this
  have hK : map ιA (ρ0 f₀) - piC π g ∈ IK := by
    have := piC_mem hπ' (hspan hmem)
    rwa [piC_sub, hrho, piC_map hπ'] at this
  obtain ⟨D₁, hD₁, y, hy, hyK⟩ := clear_mem (A := Ae) (K := K) hK
  obtain ⟨D₂, hD₂, hq⟩ := A173.clear (A := Ae) ({()} : Finset Unit) (fun _ => piC π g)
  obtain ⟨g'', hg''⟩ := hq () (Finset.mem_singleton_self _)
  have hinj : Function.Injective (map ιA : MvPolynomial σ Ae →+* MvPolynomial σ K) :=
    map_injective _ (IsFractionRing.injective Ae K)
  have hkey : C (D₁ * D₂) * ρ0 f₀ - C D₁ * g'' = C D₂ * y := by
    apply hinj
    have e1 : map ιA (C (D₁ * D₂) * ρ0 f₀ - C D₁ * g'') =
        C (ιA D₁) * C (ιA D₂) * map ιA (ρ0 f₀) - C (ιA D₁) * map ιA g'' := by
      simp only [map_sub, map_mul, map_C]
    have e2 : map ιA (C D₂ * y) = C (ιA D₂) * map ιA y := by simp only [map_mul, map_C]
    rw [e1, e2, hg'', hyK]
    ring
  have hmem0 : C (D₁ * D₂) * ρ0 f₀ - C D₁ * g'' ∈ I0 := hkey ▸ I0.mul_mem_left _ hy
  set ψ : MvPolynomial σ Ae →+* MvPolynomial σ k :=
    eval₂Hom (aeval zh : Ae →ₐ[k] MvPolynomial σ k).toRingHom X with hψ
  have hψρ : ∀ f, ψ (ρ0 f) = f := by
    intro f
    rw [hψ, coe_eval₂Hom, hρ0, eval₂_map]
    have : (aeval zh : Ae →ₐ[k] MvPolynomial σ k).toRingHom.comp (algebraMap k Ae) = C :=
      RingHom.ext fun x => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
          MvPolynomial.algebraMap_eq]
    rw [this, eval₂_eta]
  have hψI : ∀ x ∈ I0, ψ x ∈ I := by
    intro x hx
    have hle : I0 ≤ I.comap ψ := by
      rw [hI0, Ideal.span_le]
      rintro _ (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
      · show ψ (ρ0 f) ∈ I
        rw [hψρ]; exact hf
      · show ψ (ell0 j) ∈ I
        have h1 : ψ (C (X j)) = zh j := by
          rw [hψ, coe_eval₂Hom, eval₂_C]
          exact aeval_X _ _
        have h2 : ψ (ell0 j) = 0 := by
          show ψ (ρ0 (zh j) - C (X j)) = 0
          rw [map_sub, hψρ, h1, sub_self]
        rw [h2]
        exact I.zero_mem
    exact hle hx
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, C D₁ * g'', ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have hιAinj : Function.Injective ιA := IsFractionRing.injective Ae K
    have h1 : g''.totalDegree = (map ιA g'').totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective g'' hιAinj]
    rw [h1, hg'']
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_piC g).trans hg
  · have := hψI _ hmem0
    have h3 : ψ (C (D₁ * D₂)) = aeval zh (D₁ * D₂) := by
      rw [hψ, coe_eval₂Hom, eval₂_C]
      rfl
    rw [map_sub, map_mul, hψρ, h3] at this
    exact this

end Descent

end

end A186
