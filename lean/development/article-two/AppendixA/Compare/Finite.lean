import AppendixA.Compare.Choice

/-!
# Run 167 · Lemma A.2: `dim W = dim U` from finiteness on the parameter fiber (mult.tex 129–136)

The hypothesis `finiteEndomorphism` of `FiniteSystem` says that `C(s)[Y]` is finite over
`C(s)[Φ_s(Y)]`, `Φ_s = num/d`. Each `Y_j` then satisfies a monic relation over the image.
Clearing the denominators in `C(s)` (`exists_clear_finset`) and sending the relation to the
function field of `U` by `χ : C(s)[Y] → C(U)` (`χ`, defined because no nonzero polynomial in `s`
vanishes on `U`) gives `e(s̄) Ȳ_j^{N_j} = Σ_{k<N_j} a_{jk} Ȳ_j^k` with `a_{jk} ∈ v^*(C[x,Y])`.
Reducing monomials with these relations (`reduce`) bounds `h_U(m) ≤ (∏ N_j) h_W((c+1)m)`
(`hilb_U_le`), hence `dim U ≤ dim W` (`dimN_le_W`). The printed argument compares transcendence
degrees over `C(s)`; this one compares Hilbert functions, and uses the same integrality.
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

/-! ## Reduction by monic relations -/

section Reduce

variable {E : Type u} [Field E] {F : Type*} [CommRing F] [Algebra E F] {t : ℕ}

/-- A multiplicative filtration of `F` by subspaces, with `1` in degree `0`. -/
structure Filt (A : ℕ → Submodule E F) : Prop where
  mono : Monotone A
  one : (1 : F) ∈ A 0
  mul : ∀ {k l : ℕ} {x y : F}, x ∈ A k → y ∈ A l → x * y ∈ A (k + l)

lemma Filt.pow_mem {A : ℕ → Submodule E F} (hA : Filt A) {c : ℕ} {x : F} (hx : x ∈ A c)
    (n : ℕ) : x ^ n ∈ A (c * n) := by
  induction n with
  | zero => simpa using hA.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact hA.mul ih hx

/-- `Y^γ`. -/
def Yp (Y : Fin t → F) (γ : Fin t → ℕ) : F := ∏ j, Y j ^ γ j

/-- Exponents `γ < N`. -/
def box (N : Fin t → ℕ) : Finset (Fin t → ℕ) := Fintype.piFinset fun j => Finset.range (N j)

/-- `Σ_{γ < N} A_k Y^γ`. -/
def Red (A : ℕ → Submodule E F) (Y : Fin t → F) (N : Fin t → ℕ) (k : ℕ) : Submodule E F :=
  (box N).sup fun γ => (A k).map (LinearMap.mulRight E (Yp Y γ))

variable {A : ℕ → Submodule E F} {Y : Fin t → F} {N : Fin t → ℕ}

lemma Yp_add (α β : Fin t → ℕ) : Yp Y (α + β) = Yp Y α * Yp Y β := by
  simp only [Yp, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma Yp_single (j : Fin t) (k : ℕ) : Yp Y (Pi.single j k) = Y j ^ k := by
  rw [Yp, Fintype.prod_eq_single j (fun i hi => by simp [hi])]
  simp

lemma mem_Red {k : ℕ} {x : F} (hx : x ∈ A k) {γ : Fin t → ℕ} (hγ : γ ∈ box N) :
    x * Yp Y γ ∈ Red A Y N k := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulRight E (Yp Y γ)) hx
  rw [LinearMap.mulRight_apply] at h
  exact Finset.le_sup (f := fun γ => (A k).map (LinearMap.mulRight E (Yp Y γ))) hγ h

lemma Red_mono (hA : Filt A) {k l : ℕ} (h : k ≤ l) : Red A Y N k ≤ Red A Y N l :=
  Finset.sup_mono_fun fun _ _ => Submodule.map_mono (hA.mono h)

lemma mul_Red (hA : Filt A) {l k : ℕ} {x z : F} (hx : x ∈ A l) (hz : z ∈ Red A Y N k) :
    x * z ∈ Red A Y N (l + k) := by
  have : Red A Y N k ≤ (Red A Y N (l + k)).comap (LinearMap.mulLeft E x) := by
    refine Finset.sup_le fun γ hγ => ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc]
    exact mem_Red (hA.mul hx hw) hγ
  exact this hz

/-- Monomials reduce: `ε^{|α|} Y^α ∈ Σ_{γ<N} A_{c|α|} Y^γ`. -/
theorem reduce (hA : Filt A) {c : ℕ} {ε : F} (hε : ε ∈ A c) (a : Fin t → ℕ → F)
    (ha : ∀ j, ∀ k < N j, a j k ∈ A c) (hN : ∀ j, 1 ≤ N j)
    (hrel : ∀ j, ε * Y j ^ N j = ∑ k ∈ Finset.range (N j), a j k * Y j ^ k) (n : ℕ) :
    ∀ α : Fin t → ℕ, ∑ j, α j = n → ε ^ n * Yp Y α ∈ Red A Y N (c * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α hα
  by_cases hbox : α ∈ box N
  · exact mem_Red (hA.pow_mem hε n) hbox
  obtain ⟨j, hj⟩ : ∃ j, N j ≤ α j := by
    by_contra h
    push Not at h
    exact hbox (Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (h j))
  set α' := Function.update α j (α j - N j) with hα'
  have hα0 : α = α' + Pi.single j (N j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [α']; omega
    · simp [α', hi]
  have hsum : ∀ k, ∑ i, (α' + Pi.single j k : Fin t → ℕ) i = ∑ i, α' i + k := by
    intro k
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Fintype.sum_pi_single']
  have hn : n = ∑ i, α' i + N j := by rw [← hα, ← hsum (N j), ← hα0]
  have hn1 : 1 ≤ n := by have := hN j; omega
  have key : ε ^ n * Yp Y α = ∑ k ∈ Finset.range (N j),
      (a j k * ε ^ (N j - 1 - k)) * (ε ^ (∑ i, α' i + k) * Yp Y (α' + Pi.single j k)) := by
    have e1 : ε ^ n * Yp Y α = ε ^ (n - 1) * Yp Y α' * (ε * Y j ^ N j) := by
      conv_lhs => rw [hα0, Yp_add, Yp_single, show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [e1, hrel j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [Yp_add, Yp_single, show n - 1 = (N j - 1 - k) + (∑ i, α' i + k) by omega, pow_add]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 := ih (∑ i, α' i + k) (by omega) (α' + Pi.single j k) (hsum k)
  have h2 : a j k * ε ^ (N j - 1 - k) ∈ A (c + c * (N j - 1 - k)) :=
    hA.mul (ha j k hk') (hA.pow_mem hε _)
  refine Red_mono hA (le_of_eq ?_) (mul_Red hA h2 h1)
  have h3 : 1 + (N j - 1 - k) + (∑ i, α' i + k) = n := by omega
  rw [← h3]
  ring

end Reduce

/-! ## Clearing denominators in `C(s)` -/

section Clear

variable {E : Type u} [Field E] {t : ℕ}

lemma rationalize_dS (p : Polynomial E) :
    rationalize (I := Fin t) (dS p) = C (algebraMap (Polynomial E) (RatFunc E) p) := by
  rw [dS, ← Polynomial.aeval_algHom_apply]
  have h1 : rationalize (I := Fin t) (X none) =
      IsScalarTower.toAlgHom E (RatFunc E) (MvPolynomial (Fin t) (RatFunc E)) RatFunc.X := by
    simp [rationalize, MvPolynomial.algebraMap_eq]
  rw [h1, Polynomial.aeval_algHom_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq,
    ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]

lemma rationalize_C (r : E) :
    rationalize (I := Fin t) (C r) = C (algebraMap E (RatFunc E) r) := by
  rw [rationalize, aeval_C, MvPolynomial.algebraMap_apply]

lemma exists_clear (c : MvPolynomial (Fin t) (RatFunc E)) :
    ∃ e : Polynomial E, e ≠ 0 ∧ ∃ b : MvPolynomial (Option (Fin t)) E,
      rationalize b = C (algebraMap (Polynomial E) (RatFunc E) e) * c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.denom, a.denom_ne_zero, dS a.num, ?_⟩
    rw [rationalize_dS, ← C_mul]
    congr 1
    have hd : algebraMap (Polynomial E) (RatFunc E) a.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero a.denom_ne_zero
    have h := RatFunc.num_div_denom a
    calc algebraMap (Polynomial E) (RatFunc E) a.num
        = algebraMap (Polynomial E) (RatFunc E) a.denom *
          (algebraMap (Polynomial E) (RatFunc E) a.num /
            algebraMap (Polynomial E) (RatFunc E) a.denom) := (mul_div_cancel₀ _ hd).symm
      _ = _ := by rw [h]
  | add p q hp hq =>
    obtain ⟨e1, he1, b1, hb1⟩ := hp
    obtain ⟨e2, he2, b2, hb2⟩ := hq
    refine ⟨e1 * e2, mul_ne_zero he1 he2, dS e2 * b1 + dS e1 * b2, ?_⟩
    rw [map_add, map_mul, map_mul, rationalize_dS, rationalize_dS, hb1, hb2, map_mul, C_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨e, he, b, hb⟩ := hp
    refine ⟨e, he, b * X (some i), ?_⟩
    rw [map_mul, hb]
    simp [rationalize, mul_assoc]

lemma exists_clear_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → MvPolynomial (Fin t) (RatFunc E)) :
    ∃ e : Polynomial E, e ≠ 0 ∧ ∀ i ∈ s, ∃ b : MvPolynomial (Option (Fin t)) E,
      rationalize b = C (algebraMap (Polynomial E) (RatFunc E) e) * c i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s has ih =>
    obtain ⟨e1, he1, h1⟩ := ih
    obtain ⟨e2, he2, b2, hb2⟩ := exists_clear (c a)
    refine ⟨e1 * e2, mul_ne_zero he1 he2, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨dS e1 * b2, by rw [map_mul, rationalize_dS, hb2, map_mul, C_mul]; ring⟩
    · obtain ⟨b1, hb1⟩ := h1 i hi
      exact ⟨dS e2 * b1, by rw [map_mul, rationalize_dS, hb1, map_mul, C_mul]; ring⟩

end Clear

/-! ## The comparison on a component -/

section Comp

variable {E : Type u} [Field E] {t : ℕ}
  (U : Ideal (MvPolynomial (Option (Fin t)) E)) [U.IsPrime] (d : Polynomial E)
  (num : Fin t → MvPolynomial (Option (Fin t)) E)

/-- `v^*` of the polynomials of degree `≤ k`. -/
def Aψ (k : ℕ) : Submodule E (FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U)) :=
  (restrictTotalDegree (Option (Fin t)) E k).map (ψ U d num).toLinearMap

lemma mem_Aψ {G : MvPolynomial (Option (Fin t)) E} {k : ℕ} (hG : G.totalDegree ≤ k) :
    ψ U d num G ∈ Aψ U d num k :=
  Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).mpr hG)

lemma filt_Aψ : Filt (Aψ U d num) where
  mono k l h := Submodule.map_mono fun G hG => (mem_restrictTotalDegree _ _ _).mpr
    (((mem_restrictTotalDegree _ _ _).mp hG).trans h)
  one := by simpa using mem_Aψ U d num (G := 1) (k := 0) (by simp)
  mul := by
    rintro k l _ _ ⟨G, hG, rfl⟩ ⟨H, hH, rfl⟩
    have := mem_Aψ U d num ((totalDegree_mul G H).trans (Nat.add_le_add
      ((mem_restrictTotalDegree _ _ _).mp hG) ((mem_restrictTotalDegree _ _ _).mp hH)))
    simpa using this

lemma finrank_Aψ (k : ℕ) : Module.finrank E (Aψ U d num k) = hilb (Wc U d num) k := by
  unfold hilb Aψ
  rw [finrank_map_eq_of_ker_eq (Ideal.Quotient.mkₐ E (Wc U d num)).toLinearMap
    (ψ U d num).toLinearMap]
  ext G
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  simp only [AlgHom.toLinearMap_apply]
  exact ⟨fun h => RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp h),
    fun h => Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr h)⟩

omit [U.IsPrime] in
lemma ιA_dS (p : Polynomial E) : ιA U (dS (t := t) p) = Polynomial.aeval (ι U (X none)) p := by
  rw [dS, ← Polynomial.aeval_algHom_apply]; rfl

lemma ψ_dS (p : Polynomial E) : ψ U d num (dS p) = ι U (dS p) := by
  rw [← ιA_apply, ιA_dS, dS, ← Polynomial.aeval_algHom_apply]
  simp [ψ]

lemma ψ_X_none : ψ U d num (X none) = ι U (X none) := by simp [ψ]

/-- The coordinate monomials `Ȳ_j` of `U`. -/
abbrev Yb (j : Fin t) : FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) := ι U (X (some j))

/-- `h_U(m) ≤ (∏ N_j) h_W((c+1)m)` from monic relations of degree `≤ c`. -/
theorem hilb_U_le {c : ℕ} {e : Polynomial E} (he : dS e ∉ U) (hec : e.natDegree ≤ c)
    (N : Fin t → ℕ) (hred : ∀ n α, ∑ j, α j = n →
      ι U (dS e) ^ n * Yp (Yb U) α ∈ Red (Aψ U d num) (Yb U) N (c * n)) (m : ℕ) :
    hilb U m ≤ (box N).card * hilb (Wc U d num) ((c + 1) * m) := by
  classical
  set ε := ι U (dS e) with hεdef
  have hε0 : ε ≠ 0 := by rwa [Ne, ι_eq_zero]
  have hA := filt_Aψ U d num
  have hεA : ε ∈ Aψ U d num c := hA.mono hec (by
    rw [hεdef, ← ψ_dS]; exact mem_Aψ U d num (totalDegree_dS e))
  have hsA : ι U (X none) ∈ Aψ U d num 1 := by
    rw [← ψ_X_none U d num]; exact mem_Aψ U d num (by simp)
  let L : MvPolynomial (Option (Fin t)) E →ₗ[E] FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
    LinearMap.mulLeft E (ε ^ m) ∘ₗ (ιA U).toLinearMap
  have hmem : ∀ G : MvPolynomial (Option (Fin t)) E, G.totalDegree ≤ m →
      ε ^ m * ι U G ∈ Red (Aψ U d num) (Yb U) N ((c + 1) * m) := by
    intro G hG
    rw [G.as_sum, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun e' he' => ?_
    have hsz := size_le hG he'
    set b := bsum e' with hb
    have hbm : b ≤ m := by omega
    have hmono : ι U (monomial e' (G.coeff e')) = algebraMap E _ (G.coeff e') *
        (ι U (X none) ^ e' none * Yp (Yb U) (fun j => e' (some j))) := by
      rw [monomial_split]
      simp only [map_mul, map_pow, map_prod, ι_C, Yp, Yb]
    have hsplit : ε ^ m * ι U (monomial e' (G.coeff e')) = G.coeff e' •
        ((ε ^ (m - b) * ι U (X none) ^ e' none) *
          (ε ^ (∑ j, e' (some j)) * Yp (Yb U) (fun j => e' (some j)))) := by
      rw [hmono, Algebra.smul_def, show (∑ j, e' (some j)) = b from rfl,
        show ε ^ m = ε ^ (m - b) * ε ^ b by rw [← pow_add, Nat.sub_add_cancel hbm]]
      ring
    rw [hsplit]
    refine Submodule.smul_mem _ _ ?_
    have h1 := hA.mul (hA.pow_mem hεA (m - b)) (hA.pow_mem hsA (e' none))
    have h2 := mul_Red hA h1 (hred _ (fun j => e' (some j)) rfl)
    refine Red_mono hA ?_ h2
    have h3 : c * (m - b) + c * b = c * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hbm]
    have h4 : c * (∑ j, e' (some j)) = c * b := rfl
    rw [h4]
    nlinarith
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ E U).toLinearMap = LinearMap.ker L := by
    ext G
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, ιA_apply]
    rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hε0), ι_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hfA : ∀ k, Module.Finite E (Aψ U d num k) := fun k => Module.Finite.map _ _
  have : ∀ γ : Fin t → ℕ, Module.Finite E
      ((Aψ U d num ((c + 1) * m)).map (LinearMap.mulRight E (Yp (Yb U) γ))) :=
    fun γ => Module.Finite.map _ _
  obtain ⟨hF, hle⟩ := finrank_sup_le
    (fun γ => (Aψ U d num ((c + 1) * m)).map (LinearMap.mulRight E (Yp (Yb U) γ))) (box N)
  have hF' : Module.Finite E (Red (Aψ U d num) (Yb U) N ((c + 1) * m)) := hF
  calc hilb U m = Module.finrank E ((restrictTotalDegree (Option (Fin t)) E m).map L) := by
        unfold hilb; exact finrank_map_eq_of_ker_eq _ _ hker _
    _ ≤ Module.finrank E (Red (Aψ U d num) (Yb U) N ((c + 1) * m)) := by
        apply Submodule.finrank_mono
        rintro _ ⟨G, hG, rfl⟩
        have := hmem G ((mem_restrictTotalDegree _ _ _).mp hG)
        simpa [L, ιA_apply] using this
    _ ≤ ∑ γ ∈ box N, Module.finrank E
          ((Aψ U d num ((c + 1) * m)).map (LinearMap.mulRight E (Yp (Yb U) γ))) := hle
    _ ≤ ∑ γ ∈ box N, Module.finrank E (Aψ U d num ((c + 1) * m)) :=
        Finset.sum_le_sum fun γ _ => Submodule.finrank_map_le _ _
    _ = (box N).card * hilb (Wc U d num) ((c + 1) * m) := by
        rw [Finset.sum_const, smul_eq_mul, finrank_Aψ]

/-! ### `χ : C(s)[Y] → C(U)` -/

variable (hU0 : ∀ p : Polynomial E, p ≠ 0 → dS p ∉ U)
include hU0

lemma χ0_le : nonZeroDivisors (Polynomial E) ≤
    (nonZeroDivisors (FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U))).comap
      (Polynomial.aeval (R := E) (ι U (X none))) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, ← ιA_dS, ιA_apply, Ne, ι_eq_zero]
  exact hU0 p (nonZeroDivisors.ne_zero hp)

/-- `C(s) → C(U)`, `s ↦ s̄`. -/
def χK : RatFunc E →ₐ[E] FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
  RatFunc.liftAlgHom (Polynomial.aeval (ι U (X none))) (χ0_le U hU0)

/-- `C(s)[Y] → C(U)`, `Y_j ↦ Ȳ_j`. -/
def χ : MvPolynomial (Fin t) (RatFunc E) →+* FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
  eval₂Hom (χK U hU0).toRingHom (Yb U)

lemma χK_alg (p : Polynomial E) : χK U hU0 (algebraMap _ _ p) = ι U (dS p) := by
  have h := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (ι U (X none))) (χ0_le U hU0) p 1
  rw [map_one, div_one, map_one, div_one] at h
  rw [χK, h, ← ιA_dS, ιA_apply]

lemma χ_C (r : RatFunc E) : χ U hU0 (C r) = χK U hU0 r := by simp [χ]

lemma χ_X (j : Fin t) : χ U hU0 (X j) = ι U (X (some j)) := by simp [χ, Yb]

lemma χ_C_X : χ U hU0 (C RatFunc.X) = ι U (X none) := by
  rw [χ_C, ← RatFunc.algebraMap_X, χK_alg, dS, Polynomial.aeval_X]

lemma χ_C_alg (r : E) : χ U hU0 (C (algebraMap E (RatFunc E) r)) = ι U (C r) := by
  rw [χ_C, AlgHom.commutes, ι_C]

lemma χ_rat (G : MvPolynomial (Option (Fin t)) E) : χ U hU0 (rationalize G) = ι U G := by
  have h : (χ U hU0).comp (rationalize (I := Fin t)).toRingHom = ι U := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rationalize_C]
      exact χ_C_alg U hU0 r
    · rcases i with _ | j
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rationalize, aeval_X, Option.elim]
        exact χ_C_X U hU0
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rationalize, aeval_X, Option.elim]
        exact χ_X U hU0 j
  exact congrArg (fun f => f G) h

lemma χ_φ_rat (G : MvPolynomial (Option (Fin t)) E) :
    χ U hU0 (aeval (R := RatFunc E) (fun i : Fin t =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i)) (rationalize G)) =
      ψ U d num G := by
  set φ := aeval (R := RatFunc E) (fun i : Fin t =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i))
  have h : ((χ U hU0).comp φ.toRingHom).comp (rationalize (I := Fin t)).toRingHom =
      (ψ U d num).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rationalize_C]
      rw [show φ (C (algebraMap E (RatFunc E) r)) = C (algebraMap E (RatFunc E) r) by
        simp [φ, MvPolynomial.algebraMap_eq], χ_C_alg, ← ιA_apply, MvPolynomial.algHom_C,
        MvPolynomial.algHom_C]
    · rcases i with _ | j
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rationalize, aeval_X, Option.elim]
        rw [show φ (C RatFunc.X) = C RatFunc.X by simp [φ, MvPolynomial.algebraMap_eq], χ_C_X,
          ψ_X_none]
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rationalize, aeval_X, Option.elim]
        rw [show φ (X j) = C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num j)
          by simp [φ, rationalize], map_mul, χ_rat, χ_C, map_inv₀, χK_alg]
        simp [ψ, div_eq_inv_mul]
  exact congrArg (fun f => f G) h

/-- mult.tex 129–136: `dim U ≤ dim W` from finiteness on the parameter fiber. -/
theorem dimN_le_W
    (hfin : finiteEndomorphism (aeval (R := RatFunc E) (fun i =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i))).toRingHom) :
    dimN U ≤ dimN (Wc U d num) := by
  classical
  set φ := aeval (R := RatFunc E) (fun i : Fin t =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i)) with hφ
  have hint := RingHom.Finite.to_isIntegral (f := φ.toRingHom) hfin
  have hint' : ∀ j : Fin t, ∃ P : Polynomial (MvPolynomial (Fin t) (RatFunc E)),
      P.Monic ∧ P.eval₂ φ.toRingHom (X j) = 0 := fun j => hint (X j)
  choose P hPm hP0 using hint'
  set N : Fin t → ℕ := fun j => (P j).natDegree with hN
  set B := ∑ j, N j
  obtain ⟨e, he, hb⟩ := exists_clear_finset (Finset.univ ×ˢ Finset.range (B + 1))
    (fun jk : Fin t × ℕ => (P jk.1).coeff jk.2)
  choose! b hb' using hb
  have hmemS : ∀ j, ∀ k ≤ N j, (j, k) ∈ Finset.univ ×ˢ Finset.range (B + 1) := by
    intro j k hk
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    have : N j ≤ B := Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have hψb : ∀ j, ∀ k ≤ N j, ψ U d num (b (j, k)) =
      χ U hU0 (C (algebraMap _ _ e)) * χ U hU0 (φ ((P j).coeff k)) := by
    intro j k hk
    rw [← χ_φ_rat U d num hU0, ← hφ, hb' _ (hmemS j k hk), map_mul,
      show φ (C (algebraMap (Polynomial E) (RatFunc E) e)) = C (algebraMap _ _ e) by
        simp [φ, MvPolynomial.algebraMap_eq], map_mul]
  set ε := ι U (dS e) with hεdef
  have hχe : χ U hU0 (C (algebraMap _ _ e)) = ε := by rw [χ_C, χK_alg]
  have hNpos : ∀ j, 1 ≤ N j := by
    intro j
    by_contra h
    have h0 : (P j).natDegree = 0 := by simp only [hN] at h; omega
    have h1 := hP0 j
    rw [Polynomial.eq_one_of_monic_natDegree_zero (hPm j) h0, Polynomial.eval₂_one] at h1
    exact one_ne_zero h1
  have hrel : ∀ j, ε * Yb U j ^ N j =
      ∑ k ∈ Finset.range (N j), (-ψ U d num (b (j, k))) * Yb U j ^ k := by
    intro j
    have h := congrArg (fun z => χ U hU0 (C (algebraMap _ _ e)) * χ U hU0 z) (hP0 j)
    simp only [map_zero, mul_zero] at h
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum, Finset.sum_range_succ] at h
    have htop : χ U hU0 (C (algebraMap _ _ e)) *
        χ U hU0 (φ.toRingHom ((P j).coeff (P j).natDegree) * X j ^ (P j).natDegree) =
        ε * Yb U j ^ N j := by
      rw [(hPm j).coeff_natDegree, map_one, one_mul, map_pow, χ_X, hχe]
    have hlow : ∀ k ∈ Finset.range (P j).natDegree, χ U hU0 (C (algebraMap _ _ e)) *
        χ U hU0 (φ.toRingHom ((P j).coeff k) * X j ^ k) = ψ U d num (b (j, k)) * Yb U j ^ k := by
      intro k hk
      rw [hψb j k (Finset.mem_range.mp hk).le, map_mul, map_pow, χ_X]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [htop, Finset.sum_congr rfl hlow] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right h
  set c := e.natDegree + ∑ j, ∑ k ∈ Finset.range (N j), (b (j, k)).totalDegree with hc
  have hA := filt_Aψ U d num
  have hεA : ε ∈ Aψ U d num c := hA.mono (show e.natDegree ≤ c by omega) (by
    rw [hεdef, ← ψ_dS]; exact mem_Aψ U d num (totalDegree_dS e))
  have ha : ∀ j, ∀ k < N j, -ψ U d num (b (j, k)) ∈ Aψ U d num c := by
    intro j k hk
    refine Submodule.neg_mem _ (hA.mono ?_ (mem_Aψ U d num le_rfl))
    have h1 : (b (j, k)).totalDegree ≤ ∑ k' ∈ Finset.range (N j), (b (j, k')).totalDegree :=
      Finset.single_le_sum (f := fun k' => (b (j, k')).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    have h2 : ∑ k' ∈ Finset.range (N j), (b (j, k')).totalDegree ≤
        ∑ j, ∑ k ∈ Finset.range (N j), (b (j, k)).totalDegree :=
      Finset.single_le_sum (f := fun j => ∑ k' ∈ Finset.range (N j), (b (j, k')).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hred := reduce hA hεA (fun j k => -ψ U d num (b (j, k))) ha hNpos hrel
  have hbound := hilb_U_le U d num (hU0 e he) (by omega) N hred
  have hcard : 1 ≤ (box N).card := by
    rw [box, Fintype.card_piFinset]
    simp only [Finset.card_range]
    exact Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hNpos j)
  exact (compare_scaled ‹U.IsPrime› (Wc_isPrime U d num) hcard (by omega) hbound).1

end Comp

end A167
