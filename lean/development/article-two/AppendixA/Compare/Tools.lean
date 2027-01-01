import AppendixA.Descent.Glue

/-!
# Run 167 · Hilbert-function comparisons used in Lemma A.2

* `totalDegree_aeval_le`: substituting polynomials of degree `≤ q` multiplies degrees by `≤ q`;
* `hilb_le_of_comap`: an algebra map with `φ⁻¹(J) = I` sending degree `≤ m` into degree `≤ M`
  gives `h_I(m) ≤ h_J(M)`;
* `finrank_sup_le`: dimension of a finite sum of subspaces;
* `compare_scaled`: `h_I(m) ≤ c · h_J(e m)` for all `m` gives `dim I ≤ dim J`, and at equal
  dimension `d`, `deg I ≤ c e^d deg J` (mult.tex 126, 143–145: "comparing leading terms").
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163 Filter

universe u v w

variable {C : Type u} [Field C] {σ : Type v}

lemma totalDegree_aeval_le [Fintype σ] {σ' : Type w} (g : σ → MvPolynomial σ' C) {q : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ q) (F : MvPolynomial σ C) :
    (aeval g F).totalDegree ≤ q * F.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset σ), ((g i) ^ e i).totalDegree ≤ q * e i := fun i _ =>
    (totalDegree_pow _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hg i))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  have := le_totalDegree he
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

lemma hilb_le_of_comap [Finite σ] {σ' : Type w} [Finite σ'] (I : Ideal (MvPolynomial σ C))
    (J : Ideal (MvPolynomial σ' C)) (φ : MvPolynomial σ C →ₐ[C] MvPolynomial σ' C)
    (h : J.comap φ = I) {m M : ℕ}
    (hdeg : ∀ F : MvPolynomial σ C, F.totalDegree ≤ m → (φ F).totalDegree ≤ M) :
    hilb I m ≤ hilb J M := by
  unfold hilb
  rw [finrank_map_eq_of_ker_eq (Ideal.Quotient.mkₐ C I).toLinearMap
    ((Ideal.Quotient.mkₐ C J).toLinearMap ∘ₗ φ.toLinearMap) ?_]
  · apply Submodule.finrank_mono
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨φ F, (mem_restrictTotalDegree _ _ _).mpr
      (hdeg F ((mem_restrictTotalDegree _ _ _).mp hF)), rfl⟩
  · ext F
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, LinearMap.coe_comp,
      Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← h,
      Ideal.mem_comap]

lemma finrank_sup_le {M : Type*} [AddCommGroup M] [Module C M] {ι : Type*}
    (N : ι → Submodule C M) [∀ j, Module.Finite C (N j)] (s : Finset ι) :
    Module.Finite C ↥(s.sup N : Submodule C M) ∧
      Module.finrank C ↥(s.sup N : Submodule C M) ≤ ∑ j ∈ s, Module.finrank C (N j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a s has ih =>
    obtain ⟨hfin, hle⟩ := ih
    rw [Finset.sup_insert, Finset.sum_insert has]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    exact Nat.add_le_add_left hle _

lemma dimN_eq_natDegree [Fintype σ] {I : Ideal (MvPolynomial σ C)} (hI : I.IsPrime)
    {p : Polynomial ℚ} (hp : IsHilbPoly I p) : dimN I = p.natDegree := by
  have h := (dim_eq_dimN hI).symm.trans (dim_eq hI hp)
  exact_mod_cast h

/-- Comparing leading terms of `h_I(m) ≤ c · h_J(e m)`. -/
lemma compare_scaled [Fintype σ] {I J : Ideal (MvPolynomial σ C)} (hI : I.IsPrime)
    (hJ : J.IsPrime) {c e : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : ∀ m, hilb I m ≤ c * hilb J (e * m)) :
    dimN I ≤ dimN J ∧ (dimN I = dimN J → deg I ≤ c * e ^ dimN J * deg J) := by
  obtain ⟨p, hp⟩ := exists_isHilbPoly I
  obtain ⟨r, hr⟩ := exists_isHilbPoly J
  set r' : Polynomial ℚ := Polynomial.C (c : ℚ) * r.comp (Polynomial.C (e : ℚ) * Polynomial.X)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hlin : (Polynomial.C (e : ℚ) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ he0
  have hr'deg : r'.natDegree = r.natDegree := by
    rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_comp, hlin, mul_one]
  have hT : Tendsto (fun m : ℕ => e * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by omega)) tendsto_id
  have hev : ∀ᶠ m : ℕ in atTop, p.eval (m : ℚ) ≤ r'.eval (m : ℚ) := by
    filter_upwards [hp, hT.eventually hr] with m h1 h2
    have h2' : r.eval ((e * m : ℕ) : ℚ) = (hilb J (e * m) : ℚ) := h2
    simp only [r', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_X]
    rw [h1, show (e : ℚ) * m = ((e * m : ℕ) : ℚ) by push_cast; ring, h2']
    exact_mod_cast h m
  have hlc : 0 < p.leadingCoeff := by
    have h0 := deg_pos hI.ne_top
    rw [deg_eq hp, OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.projectiveDegree] at h0
    have hf : (0 : ℚ) < p.natDegree.factorial := by exact_mod_cast Nat.factorial_pos _
    exact pos_of_mul_pos_right h0 hf.le
  have hdim := OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Growth.compare_degree
    le_rfl hlc hev
  rw [hr'deg] at hdim
  rw [dimN_eq_natDegree hI hp, dimN_eq_natDegree hJ hr]
  refine ⟨hdim, fun hd => ?_⟩
  have hco := OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Growth.compare_coeff
    (d := r.natDegree) hd.le hr'deg.le hev
  have hcomp : r'.coeff r.natDegree = c * (r.leadingCoeff * e ^ r.natDegree) := by
    simp only [r', Polynomial.coeff_C_mul]
    congr 1
    have hnd : (r.comp (Polynomial.C (e : ℚ) * Polynomial.X)).natDegree = r.natDegree := by
      rw [Polynomial.natDegree_comp, hlin, mul_one]
    rw [← hnd, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_comp (by rw [hlin]; omega),
      Polynomial.leadingCoeff_C_mul_X, hnd]
  have hpl : p.coeff r.natDegree = p.leadingCoeff := by rw [← hd]; rfl
  rw [hcomp, hpl] at hco
  rw [deg_eq hp, deg_eq hr, OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.projectiveDegree,
    OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.projectiveDegree, hd]
  calc (r.natDegree.factorial : ℚ) * p.leadingCoeff
      ≤ r.natDegree.factorial * (c * (r.leadingCoeff * e ^ r.natDegree)) :=
        mul_le_mul_of_nonneg_left hco (by positivity)
    _ = c * e ^ r.natDegree * (r.natDegree.factorial * r.leadingCoeff) := by ring

end A167
