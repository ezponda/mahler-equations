import AppendixA.Order.Cut

/-!
# Run 160 · Hilbert functions of intersections

Affine route to additivity of the degree, without homogenization:

* `hilb_inf_le`: `h_{I∩J}(m) ≤ h_I(m) + h_J(m)` (codimensions in `C[x]_{≤m}`);
* `hilb_add_le_inf`: `h_I(m) + h_J(m) ≤ h_{I∩J}(m + c)` when some `g ∈ J` is a non-zero-divisor
  modulo `I` and some `g' ∈ I` is one modulo `J`, both of degree `≤ c`. The two images
  `g·C[x]_{≤m}` and `g'·C[x]_{≤m}` in `C[x]/(I∩J)` meet in `0`.
-/

noncomputable section

namespace A160

open MvPolynomial A152 A158 Module

universe u v

variable {C : Type u} [Field C] {σ : Type v}

/-- Two linear maps with the same kernel have images of the same dimension on any finite
submodule. -/
lemma finrank_map_eq_of_ker_eq {M N N' : Type*} [AddCommGroup M] [Module C M] [AddCommGroup N]
    [Module C N] [AddCommGroup N'] [Module C N'] (φ : M →ₗ[C] N) (ψ : M →ₗ[C] N')
    (h : LinearMap.ker φ = LinearMap.ker ψ) (W : Submodule C M) [Module.Finite C W] :
    finrank C (W.map φ) = finrank C (W.map ψ) := by
  have h1 := (φ.domRestrict W).finrank_range_add_finrank_ker
  have h2 := (ψ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, h] at h1
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h2
  omega

lemma ker_mk (I : Ideal (MvPolynomial σ C)) :
    LinearMap.ker (Ideal.Quotient.mkₐ C I).toLinearMap = I.restrictScalars C := by
  ext f; simp [Ideal.Quotient.eq_zero_iff_mem]

/-- `h_I(m) + dim (C[x]_{≤m} ∩ I) = dim C[x]_{≤m}`. -/
lemma hilb_add_finrank [Finite σ] (I : Ideal (MvPolynomial σ C)) (m : ℕ) :
    hilb I m + finrank C ((I.restrictScalars C).comap (restrictTotalDegree σ C m).subtype) =
      finrank C (restrictTotalDegree σ C m) := by
  have h := ((Ideal.Quotient.mkₐ C I).toLinearMap.domRestrict
    (restrictTotalDegree σ C m)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_mk] at h
  exact h

lemma hilb_top (m : ℕ) : hilb (⊤ : Ideal (MvPolynomial σ C)) m = 0 := by
  unfold hilb
  have : Subsingleton (MvPolynomial σ C ⧸ (⊤ : Ideal (MvPolynomial σ C))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact finrank_zero_of_subsingleton

lemma hilb_mono [Finite σ] (I : Ideal (MvPolynomial σ C)) {m m' : ℕ} (h : m ≤ m') :
    hilb I m ≤ hilb I m' :=
  Submodule.finrank_mono (Submodule.map_mono fun f hf => by
    rw [mem_restrictTotalDegree] at hf ⊢; omega)

lemma hilb_anti [Finite σ] {I J : Ideal (MvPolynomial σ C)} (h : I ≤ J) (m : ℕ) :
    hilb J m ≤ hilb I m := by
  have e : (Ideal.Quotient.mkₐ C J).toLinearMap =
      (Ideal.Quotient.factorₐ C h).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ C I).toLinearMap := by
    ext; rfl
  unfold hilb
  rw [e, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-- Codimension of an intersection is at most the sum of codimensions. -/
theorem hilb_inf_le [Finite σ] (I J : Ideal (MvPolynomial σ C)) (m : ℕ) :
    hilb (I ⊓ J) m ≤ hilb I m + hilb J m := by
  set W := restrictTotalDegree σ C m
  set a := (I.restrictScalars C).comap W.subtype
  set b := (J.restrictScalars C).comap W.subtype
  have hI : hilb I m + finrank C a = finrank C W := hilb_add_finrank I m
  have hJ : hilb J m + finrank C b = finrank C W := hilb_add_finrank J m
  have e : ((I ⊓ J).restrictScalars C).comap W.subtype = a ⊓ b := by
    ext; simp [a, b]
  have hIJ : hilb (I ⊓ J) m + finrank C ↥(a ⊓ b) = finrank C W := by
    rw [← e]; exact hilb_add_finrank (I ⊓ J) m
  have hs : finrank C ↥(a ⊔ b) + finrank C ↥(a ⊓ b) = finrank C a + finrank C b :=
    Submodule.finrank_sup_add_finrank_inf_eq a b
  have hle : finrank C ↥(a ⊔ b) ≤ finrank C W := Submodule.finrank_le _
  omega

lemma mem_restrict_mul {g f : MvPolynomial σ C} {c m : ℕ} (hg : g.totalDegree ≤ c)
    (hf : f ∈ restrictTotalDegree σ C m) : g * f ∈ restrictTotalDegree σ C (m + c) := by
  rw [mem_restrictTotalDegree] at hf ⊢
  exact (totalDegree_mul g f).trans (by omega)

/-- `h_I(m) = dim (g · C[x]_{≤m} mod K)` when `g f ∈ K ↔ f ∈ I`. -/
lemma hilb_eq_map_mul [Finite σ] (I K : Ideal (MvPolynomial σ C)) (g : MvPolynomial σ C)
    (h : ∀ f, g * f ∈ K ↔ f ∈ I) (m : ℕ) :
    hilb I m = finrank C ((restrictTotalDegree σ C m).map
      ((Ideal.Quotient.mkₐ C K).toLinearMap ∘ₗ LinearMap.mulLeft C g)) := by
  unfold hilb
  apply finrank_map_eq_of_ker_eq
  ext f
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, h]

/-- Superadditivity with a shift. -/
theorem hilb_add_le_inf [Finite σ] (I J : Ideal (MvPolynomial σ C)) (g g' : MvPolynomial σ C)
    {c : ℕ} (hgJ : g ∈ J) (hgI : ∀ f, g * f ∈ I → f ∈ I) (hg'I : g' ∈ I)
    (hg'J : ∀ f, g' * f ∈ J → f ∈ J) (hc : g.totalDegree ≤ c) (hc' : g'.totalDegree ≤ c)
    (m : ℕ) : hilb I m + hilb J m ≤ hilb (I ⊓ J) (m + c) := by
  set mk := (Ideal.Quotient.mkₐ C (I ⊓ J)).toLinearMap
  set W := restrictTotalDegree σ C m
  set V₁ := W.map (mk ∘ₗ LinearMap.mulLeft C g)
  set V₂ := W.map (mk ∘ₗ LinearMap.mulLeft C g')
  have e₁ : hilb I m = finrank C V₁ := hilb_eq_map_mul I (I ⊓ J) g (fun f =>
    ⟨fun h => hgI f h.1, fun h => ⟨I.mul_mem_left g h, J.mul_mem_right f hgJ⟩⟩) m
  have e₂ : hilb J m = finrank C V₂ := hilb_eq_map_mul J (I ⊓ J) g' (fun f =>
    ⟨fun h => hg'J f h.2, fun h => ⟨I.mul_mem_right f hg'I, J.mul_mem_left g' h⟩⟩) m
  have hinf : V₁ ⊓ V₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨f, -, rfl⟩, ⟨f', -, hf'⟩⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at hf' ⊢
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    rw [Ideal.Quotient.eq] at hf'
    have h1 : g * f ∈ I := by
      have := hf'.1
      have h2 : g' * f' ∈ I := I.mul_mem_right f' hg'I
      simpa using I.sub_mem h2 this
    exact ⟨h1, J.mul_mem_right f hgJ⟩
  have hsup : V₁ ⊔ V₂ ≤ (restrictTotalDegree σ C (m + c)).map mk := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨f, hf, rfl⟩
    · exact ⟨g * f, mem_restrict_mul hc hf, rfl⟩
    · exact ⟨g' * f, mem_restrict_mul hc' hf, rfl⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  rw [hinf, finrank_bot] at hs
  have hle : finrank C ↥(V₁ ⊔ V₂) ≤ hilb (I ⊓ J) (m + c) := Submodule.finrank_mono hsup
  rw [e₁, e₂]
  omega

end A160
