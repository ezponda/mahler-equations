import CandidateI.Thin.CompClasses

/-!
# Lemma `thincomp`(ii): the twist by the rotations

Article I-R9, proof of Lemma `thincomp`(ii) (`paper/thin.tex`).

* `coeff_X_pow_mul_rescale`: `coef_n(z^j g(ζz)) = ζ^{n−j} coef_n(z^j g)` for `j ≤ n`.
* `ob_twist`: if `ζ^{n−j}` takes one value `ω(𝒞)` on the indices `n ∈ 𝒞` where `z^j g` has a
  nonzero coefficient, then `ob(z^j g(ζz)) = Ω ob(z^j g)` with `Ω = diag(ω)`.
* `pow_eq_of_dvd`, `rho`, `rho_spec`: from Lemma `thinpack`(ii) (`q ∣ n − n'` for two
  representations in one packet) and `ζ^q = 1`, the value `ω(𝒞) = ζ^{ϱ(𝒞)}`.
* `twist_incl`: `T X_0 ⊂ Ω Y` for `T = T̃` of `F = f(ζz)` and `V_0` spanned by `z^j y_a` with
  `y_a(ζz) = y_a(z)`, when the observations of the columns `z^j y_a f` lie in `Y`.
* `thincomp_ii`: `dim 𝒪X_0 ≤ k dim Y`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Finset

variable {K : Type*} [Field K] {ι : Type*}

theorem coeff_X_pow_mul_rescale (ζ : K) (g : K⟦X⟧) (j n : ℕ) :
    PowerSeries.coeff n (X ^ j * rescale ζ g) =
      if j ≤ n then ζ ^ (n - j) * PowerSeries.coeff n (X ^ j * g) else 0 := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs
  · exact coeff_rescale g ζ (n - j)
  · rfl

/-- The diagonal map `diag(ω)` of `K^𝔆`. -/
noncomputable def diagMap (ω : ι → K) : (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun c => ω c • LinearMap.proj c

theorem diagMap_apply (ω : ι → K) (ξ : ι → K) (c : ι) : diagMap ω ξ c = ω c * ξ c := by
  simp [diagMap]

theorem ob_twist (C : ι → Finset ℕ) (α ζ : K) (ω : ι → K) (j : ℕ) (g : K⟦X⟧)
    (h : ∀ c, ∀ n ∈ C c, PowerSeries.coeff n (X ^ j * g) ≠ 0 → ζ ^ (n - j) = ω c) :
    ob C α (X ^ j * rescale ζ g) = diagMap ω (ob C α (X ^ j * g)) := by
  funext c
  rw [diagMap_apply, ob_apply, ob_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [coeff_X_pow_mul_rescale]
  by_cases h0 : PowerSeries.coeff n (X ^ j * g) = 0
  · rw [h0]
    split_ifs <;> simp
  · have hjn : j ≤ n := by
      by_contra hjn
      apply h0
      rw [coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun h' => absurd h' hjn
    rw [ite_eq_left hjn, h c n hn h0]
    ring

theorem pow_eq_of_dvd {ζ : K} {q : ℕ} (hq : ζ ^ q = 1) (hq0 : 0 < q) {m m' : ℕ}
    (h : (q : ℤ) ∣ (m : ℤ) - m') : ζ ^ m = ζ ^ m' := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0.ne'] at hq
    exact zero_ne_one hq
  obtain ⟨t, ht⟩ := h
  have e1 : (m : ℤ) = m' + q * t := by linarith
  calc ζ ^ m = ζ ^ (m : ℤ) := (zpow_natCast ζ m).symm
    _ = ζ ^ ((m' : ℤ) + q * t) := by rw [e1]
    _ = ζ ^ (m' : ℤ) * (ζ ^ (q : ℤ)) ^ t := by rw [zpow_add₀ hζ, zpow_mul]
    _ = ζ ^ m' := by rw [zpow_natCast, zpow_natCast, hq, one_zpow, mul_one]

open Classical in
/-- `ζ^{ϱ(𝒞)}`: the value of `ζ^m` at a representation `m` of the packet `𝒞`. -/
noncomputable def rho (Rep : ι → ℕ → Prop) (ζ : K) (c : ι) : K :=
  if h : ∃ m, Rep c m then ζ ^ Classical.choose h else 1

theorem rho_spec (Rep : ι → ℕ → Prop) {ζ : K} {q : ℕ} (hq : ζ ^ q = 1) (hq0 : 0 < q)
    (hRep : ∀ c m m', Rep c m → Rep c m' → (q : ℤ) ∣ (m : ℤ) - m') {c : ι} {m : ℕ}
    (hm : Rep c m) : ζ ^ m = rho Rep ζ c := by
  unfold rho
  split_ifs with h0
  · exact pow_eq_of_dvd hq hq0 (hRep c m _ hm (Classical.choose_spec h0))
  · exact absurd ⟨m, hm⟩ h0

/-- **Lemma `thincomp`(ii), inclusion** `T X_0 ⊂ Ω Y`. -/
theorem twist_incl (C : ι → Finset ℕ) (α : K) {Γ : Type*} (j : Γ → ℕ) (Y0 : Γ → K⟦X⟧)
    (f : K⟦X⟧) (ζ : K) (ω : ι → K) (T : (ι → K) →ₗ[K] (ι → K)) (Ycol : Submodule K (ι → K))
    (hinv : ∀ a, rescale ζ (Y0 a) = Y0 a)
    (hT : ∀ a, ob C α (rescale ζ f * (X ^ j a * Y0 a)) = T (ob C α (X ^ j a * Y0 a)))
    (hcol : ∀ a, ob C α (X ^ j a * (Y0 a * f)) ∈ Ycol)
    (hrep : ∀ a c, ∀ n ∈ C c, PowerSeries.coeff n (X ^ j a * (Y0 a * f)) ≠ 0 →
      ζ ^ (n - j a) = ω c) :
    ((Submodule.span K (Set.range fun a => X ^ j a * Y0 a)).map (ob C α)).map T ≤
      Ycol.map (diagMap ω) := by
  rw [← Submodule.map_comp, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨_, hcol a, ?_⟩
  have e1 : rescale ζ f * (X ^ j a * Y0 a) = X ^ j a * rescale ζ (Y0 a * f) := by
    rw [map_mul, hinv a]
    ring
  rw [LinearMap.comp_apply, ← hT a, e1, ob_twist C α ζ ω (j a) _ (hrep a)]

/-- **Lemma `thincomp`(ii)**: `dim 𝒪X_0 ≤ k dim Y`, for operators `T_o = T̃_{F_o}` with
`F_o = f_o(ζ_{i(o)} z)`, `i(o) < k`. -/
theorem thincomp_ii [Fintype ι] (C : ι → Finset ℕ) (α : K) {Γ O : Type*} {k : ℕ}
    (j : Γ → ℕ) (Y0 : Γ → K⟦X⟧) (f : O → K⟦X⟧) (i : O → Fin k) (ζ : Fin k → K)
    (ω : Fin k → ι → K) (T : O → (ι → K) →ₗ[K] (ι → K)) (Ycol : Submodule K (ι → K))
    (hinv : ∀ i' a, rescale (ζ i') (Y0 a) = Y0 a)
    (hT : ∀ o a, ob C α (rescale (ζ (i o)) (f o) * (X ^ j a * Y0 a)) =
      T o (ob C α (X ^ j a * Y0 a)))
    (hcol : ∀ o a, ob C α (X ^ j a * (Y0 a * f o)) ∈ Ycol)
    (hrep : ∀ o a c, ∀ n ∈ C c, PowerSeries.coeff n (X ^ j a * (Y0 a * f o)) ≠ 0 →
      ζ (i o) ^ (n - j a) = ω (i o) c) :
    Module.finrank K ↥(⨆ o, ((Submodule.span K (Set.range fun a => X ^ j a * Y0 a)).map
      (ob C α)).map (T o)) ≤ k * Module.finrank K Ycol :=
  dim_act_le (fun i' => diagMap (ω i')) Ycol _ T i fun o =>
    twist_incl C α j Y0 (f o) (ζ (i o)) (ω (i o)) (T o) Ycol (hinv (i o)) (hT o) (hcol o) (hrep o)

end CandidateI.Thin.Comp
