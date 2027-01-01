import AppendixA.Compare.Tools

/-!
# Run 167 · Lemma A.2, first part: the components of `u⁻¹V` (mult.tex 111–126)

Coordinates `Option (Fin t)`: `none` is `x` on the target and `s` on the source of
`u(s, Y) = (s^q, Y)`. With `A = C[V]` and `x̄ ≠ 0`, the coordinate algebra of `u⁻¹V` is
`C[s, Y]/J`, `J = u^*(I(V))`. It embeds into `Frac(A)[T]/(T^q − x̄)` (`Θ`, `ker Θ = J`), a reduced
ring because `T^q − x̄` is separable. Hence `J` is radical, and `u^*(g)` is a nonzerodivisor
modulo `J` for `g ∉ I(V)`: every component `U` dominates `V`.

`h_V(m) ≤ h_U(q m)` and `h_U(m) ≤ q · h_V(m)` then give `dim U = dim V` and `deg U ≤ q deg V`.
The second inequality replaces the printed cylinder-and-cut argument (mult.tex 120–126) by the
division `s^{qa+j} = s^j u^*(x^a)`, which keeps degrees.
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

variable {E : Type u} [Field E] {t : ℕ}

/-- `u^*`: `x ↦ s^q`, `Y ↦ Y`. -/
def pw (q : ℕ) : MvPolynomial (Option (Fin t)) E →ₐ[E] MvPolynomial (Option (Fin t)) E :=
  aeval fun i => Option.elim i (X none ^ q) (fun j => X (some j))

@[simp] lemma pw_X_none (q : ℕ) :
    pw q (X none : MvPolynomial (Option (Fin t)) E) = X none ^ q := by
  simp [pw]

@[simp] lemma pw_X_some (q : ℕ) (j : Fin t) :
    pw q (X (some j) : MvPolynomial (Option (Fin t)) E) = X (some j) := by
  simp [pw]

@[simp] lemma pw_C (q : ℕ) (a : E) : pw q (C a : MvPolynomial (Option (Fin t)) E) = C a := by
  simp [pw]

lemma totalDegree_pw (q : ℕ) (hq : 1 ≤ q) (F : MvPolynomial (Option (Fin t)) E) :
    (pw q F).totalDegree ≤ q * F.totalDegree :=
  totalDegree_aeval_le _ (fun i => by
    cases i with
    | none => simp [totalDegree_X_pow]
    | some j => simp [totalDegree_X]; omega) F

/-- Division by `s^q`: `f = Σ_{j<q} s^j · u^*(g_j)` with `deg g_j ≤ deg f`. -/
lemma decomp {q : ℕ} (hq : 0 < q) (f : MvPolynomial (Option (Fin t)) E) :
    ∃ g : ℕ → MvPolynomial (Option (Fin t)) E,
      f = ∑ j ∈ Finset.range q, X none ^ j * pw q (g j) ∧
        ∀ j, (g j).totalDegree ≤ f.totalDegree := by
  classical
  let red : (Option (Fin t) →₀ ℕ) → MvPolynomial (Option (Fin t)) E := fun e =>
    X none ^ (e none / q) * ∏ i : Fin t, X (some i) ^ e (some i)
  have hmono : ∀ e : Option (Fin t) →₀ ℕ,
      monomial e (1 : E) = X none ^ (e none % q) * pw q (red e) := by
    intro e
    have h1 : pw q (red e) = (X none ^ q) ^ (e none / q) * ∏ i : Fin t, X (some i) ^ e (some i) := by
      simp only [red, map_mul, map_pow, map_prod, pw_X_none, pw_X_some]
    have h2 : monomial e (1 : E) = X none ^ e none * ∏ i : Fin t, X (some i) ^ e (some i) := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fintype.prod_option]
    rw [h1, h2, ← mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have hdeg : ∀ e : Option (Fin t) →₀ ℕ, (red e).totalDegree ≤ e.sum (fun _ n => n) := by
    intro e
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
    refine Nat.add_le_add (Nat.div_le_self _ _) ?_
    refine (totalDegree_finsetProd _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  refine ⟨fun j => ∑ e ∈ f.support with e none % q = j, C (coeff e f) * red e, ?_, fun j => ?_⟩
  · calc f = ∑ e ∈ f.support, monomial e (coeff e f) := f.as_sum
      _ = ∑ j ∈ Finset.range q, ∑ e ∈ f.support with e none % q = j,
            monomial e (coeff e f) :=
          by rw [Finset.sum_fiberwise_of_maps_to
            (g := fun e : Option (Fin t) →₀ ℕ => e none % q)
            (fun e _ => Finset.mem_range.mpr (Nat.mod_lt _ hq))]
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨-, hj⟩ := Finset.mem_filter.mp he
          rw [map_mul, pw_C, ← hj, mul_left_comm, ← hmono, C_mul_monomial, mul_one]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hdeg e).trans (le_totalDegree (Finset.mem_filter.mp he).1)

/-! ## The reduced algebra `Frac(C[V])[T]/(T^q − x̄)` -/

section Theta

variable (q : ℕ) (V : Ideal (MvPolynomial (Option (Fin t)) E)) [hV : V.IsPrime]

/-- `C[x, Y] → Frac(C[V])`. -/
def ι : MvPolynomial (Option (Fin t)) E →+* FractionRing (MvPolynomial (Option (Fin t)) E ⧸ V) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk V)

lemma ι_eq_zero {F : MvPolynomial (Option (Fin t)) E} : ι V F = 0 ↔ F ∈ V := by
  simp [ι, Ideal.Quotient.eq_zero_iff_mem]

/-- `T^q − x̄`. -/
def poly : Polynomial (FractionRing (MvPolynomial (Option (Fin t)) E ⧸ V)) :=
  Polynomial.X ^ q - Polynomial.C (ι V (X none))

/-- `C[s, Y] → Frac(C[V])[T]/(T^q − x̄)`, `s ↦ T`, `Y ↦ Ȳ`. -/
def Θ : MvPolynomial (Option (Fin t)) E →+* AdjoinRoot (poly q V) :=
  eval₂Hom ((AdjoinRoot.of (poly q V)).comp ((ι V).comp C))
    (fun i => Option.elim i (AdjoinRoot.root (poly q V))
      (fun j => AdjoinRoot.of (poly q V) (ι V (X (some j)))))

lemma Θ_X_none : Θ q V (X none) = AdjoinRoot.root (poly q V) := by
  simp [Θ]

lemma Θ_pw (F : MvPolynomial (Option (Fin t)) E) :
    Θ q V (pw q F) = AdjoinRoot.of (poly q V) (ι V F) := by
  have h : (Θ q V).comp (pw q).toRingHom = (AdjoinRoot.of (poly q V)).comp (ι V) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [Θ]
    · cases i with
      | none =>
        have h0 : AdjoinRoot.mk (poly q V)
            (Polynomial.X ^ q - Polynomial.C (ι V (X none))) = 0 := AdjoinRoot.mk_self
        rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
        simpa [Θ] using h0
      | some j => simp [Θ]
  exact RingHom.congr_fun h F

lemma map_le_ker : Ideal.map (pw q) V ≤ RingHom.ker (Θ q V) := by
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap, RingHom.mem_ker, Θ_pw, (ι_eq_zero V).mpr hF, map_zero]

lemma ker_le_map (hq : 0 < q) : RingHom.ker (Θ q V) ≤ Ideal.map (pw q) V := by
  intro f hf
  obtain ⟨g, hfg, -⟩ := decomp hq f
  have hmon : (poly q V).Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hdeg : (poly q V).natDegree = q := Polynomial.natDegree_X_pow_sub_C
  set P : Polynomial (FractionRing (MvPolynomial (Option (Fin t)) E ⧸ V)) :=
    ∑ j : Fin q, Polynomial.C (ι V (g j)) * Polynomial.X ^ (j : ℕ) with hPdef
  have hfg' : f = ∑ j : Fin q, X none ^ (j : ℕ) * pw q (g j) := by
    rw [hfg, Finset.sum_range (fun j => X none ^ j * pw q (g j))]
  have hP : AdjoinRoot.mk (poly q V) P = Θ q V f := by
    rw [hfg', hPdef, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Θ_X_none, Θ_pw,
      mul_comm]
  have hP0 : P = 0 := by
    rw [RingHom.mem_ker] at hf
    rw [hf, AdjoinRoot.mk_eq_zero] at hP
    refine Polynomial.eq_zero_of_dvd_of_degree_lt hP ?_
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact Polynomial.degree_sum_fin_lt _
  have hg : ∀ j : Fin q, g j ∈ V := by
    intro j
    have h := congrArg (fun p => Polynomial.coeff p (j : ℕ)) hP0
    simp only [hPdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single j (fun b _ hb => ite_eq_right_iff.mpr (fun h' => absurd (Fin.ext h').symm hb))
      (fun h' => absurd (Finset.mem_univ j) h'), if_pos rfl] at h
    exact (ι_eq_zero V).mp h
  rw [hfg']
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hg j))

lemma ker_eq (hq : 0 < q) : RingHom.ker (Θ q V) = Ideal.map (pw q) V :=
  le_antisymm (ker_le_map q V hq) (map_le_ker q V)

lemma natCast_notMem (hq : (q : E) ≠ 0) : (q : MvPolynomial (Option (Fin t)) E) ∉ V := by
  intro h
  apply hV.ne_top
  rw [Ideal.eq_top_iff_one]
  rw [show (q : MvPolynomial (Option (Fin t)) E) = C (q : E) from (map_natCast C q).symm] at h
  have h1 : C (q : E)⁻¹ * C (q : E) ∈ V := V.mul_mem_left _ h
  rwa [← C_mul, inv_mul_cancel₀ hq, C_1] at h1

/-- `J = u^*(I(V))` is radical (mult.tex 112–116). -/
lemma isRadical_ker (hq : (q : E) ≠ 0) (hx : X none ∉ V) : (RingHom.ker (Θ q V)).IsRadical := by
  have hq' : ((q : ℕ) : FractionRing (MvPolynomial (Option (Fin t)) E ⧸ V)) ≠ 0 := by
    rw [← map_natCast (ι V), Ne, ι_eq_zero]
    exact natCast_notMem q V hq
  have hsep : (poly q V).Separable :=
    Polynomial.separable_X_pow_sub_C _ hq' (by rwa [Ne, ι_eq_zero])
  have hrad : IsRadical (poly q V) := hsep.squarefree.isRadical
  rw [Ideal.isRadical_iff_pow_one_lt 2 one_lt_two]
  intro f hf
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (Θ q V f)
  rw [RingHom.mem_ker] at hf ⊢
  rw [map_pow, ← hP, ← map_pow, AdjoinRoot.mk_eq_zero] at hf
  rw [← hP, AdjoinRoot.mk_eq_zero]
  exact hrad 2 P hf

/-- `u^*(g)` is a nonzerodivisor modulo `J` when `g ∉ I(V)` (mult.tex 117–119). -/
lemma mem_ker_of_mul {g f : MvPolynomial (Option (Fin t)) E} (hg : g ∉ V)
    (h : pw q g * f ∈ RingHom.ker (Θ q V)) : f ∈ RingHom.ker (Θ q V) := by
  rw [RingHom.mem_ker, map_mul, Θ_pw] at h
  rw [RingHom.mem_ker]
  have hu : IsUnit (AdjoinRoot.of (poly q V) (ι V g)) :=
    (IsUnit.mk0 _ (by rwa [Ne, ι_eq_zero])).map _
  exact hu.mul_right_eq_zero.mp h

end Theta

/-! ## Components of `u⁻¹V` -/

section Components

variable {q : ℕ} {V : Ideal (MvPolynomial (Option (Fin t)) E)} [hV : V.IsPrime]

/-- Every component of `u⁻¹V` dominates `V` (mult.tex 117–119). -/
theorem comap_pw (hq0 : 0 < q) (hq : (q : E) ≠ 0) (hx : X none ∉ V)
    {U : Ideal (MvPolynomial (Option (Fin t)) E)} (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) :
    U.comap (pw q) = V := by
  classical
  set J := Ideal.map (pw q) V with hJdef
  have hJ : RingHom.ker (Θ q V) = J := ker_eq q V hq0
  have hrad : J.radical = J :=
    le_antisymm (by rw [← hJ]; exact isRadical_ker q V hq hx) Ideal.le_radical
  refine le_antisymm (fun g hg => ?_) ((Ideal.le_comap_map).trans (Ideal.comap_mono hU.1.2))
  rw [Ideal.mem_comap] at hg
  by_contra hgV
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  set S := hfin.toFinset.erase U
  have hnot : ¬ S.inf id ≤ U := by
    rw [Ideal.IsPrime.inf_le' hU.1.1]
    rintro ⟨U', hU'S, hU'U⟩
    obtain ⟨hne, hU'm⟩ := Finset.mem_erase.mp hU'S
    rw [Set.Finite.mem_toFinset] at hU'm
    exact hne (le_antisymm hU'U (hU.2 hU'm.1 hU'U))
  obtain ⟨f, hfS, hfU⟩ := SetLike.not_le_iff_exists.mp hnot
  have hgf : pw q g * f ∈ J := by
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.mpr fun U' hU' => ?_
    by_cases h : U' = U
    · subst h; exact Ideal.mul_mem_right _ _ hg
    · have hS : U' ∈ S := Finset.mem_erase.mpr ⟨h, (Set.Finite.mem_toFinset _).mpr hU'⟩
      exact Ideal.mul_mem_left _ _ (Finset.inf_le (f := id) hS hfS)
  rw [← hJ] at hgf
  have h := mem_ker_of_mul q V hgV hgf
  rw [hJ] at h
  exact hfU (hU.1.2 h)

lemma X_notMem_comp (hq0 : 0 < q) (hq : (q : E) ≠ 0) (hx : X none ∉ V)
    {U : Ideal (MvPolynomial (Option (Fin t)) E)} (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) :
    X none ∉ U := by
  intro h
  apply hx
  rw [← comap_pw hq0 hq hx hU, Ideal.mem_comap, pw_X_none]
  exact Ideal.pow_mem_of_mem _ h _ hq0

lemma hilb_le_comp (hq0 : 0 < q) (hq : (q : E) ≠ 0) (hx : X none ∉ V)
    {U : Ideal (MvPolynomial (Option (Fin t)) E)} (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes)
    (m : ℕ) : hilb V m ≤ hilb U (q * m) :=
  hilb_le_of_comap V U (pw q) (comap_pw hq0 hq hx hU)
    (fun F hF => (totalDegree_pw q hq0 F).trans (Nat.mul_le_mul_left q hF))

lemma comp_le_hilb (hq0 : 0 < q) (hq : (q : E) ≠ 0) (hx : X none ∉ V)
    {U : Ideal (MvPolynomial (Option (Fin t)) E)} (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes)
    (m : ℕ) : hilb U m ≤ q * hilb V m := by
  classical
  have hUc := comap_pw hq0 hq hx hU
  have hxU := X_notMem_comp hq0 hq hx hU
  let Lj : ℕ → MvPolynomial (Option (Fin t)) E →ₗ[E] (MvPolynomial (Option (Fin t)) E ⧸ U) :=
    fun j => (Ideal.Quotient.mkₐ E U).toLinearMap ∘ₗ (LinearMap.mulLeft E (X none ^ j)) ∘ₗ
      (pw q).toLinearMap
  let N : ℕ → Submodule E (MvPolynomial (Option (Fin t)) E ⧸ U) :=
    fun j => (restrictTotalDegree _ E m).map (Lj j)
  have hN : ∀ j, Module.finrank E (N j) = hilb V m := by
    intro j
    unfold hilb
    symm
    apply finrank_map_eq_of_ker_eq
    ext F
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, Lj, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply]
    constructor
    · intro hF; exact U.mul_mem_left _ (hU.1.2 (Ideal.mem_map_of_mem _ hF))
    · intro h
      rcases hU.1.1.mem_or_mem h with h1 | h1
      · exact absurd (hU.1.1.mem_of_pow_mem _ h1) hxU
      · rw [← hUc]; exact h1
  have hle : (restrictTotalDegree _ E m).map (Ideal.Quotient.mkₐ E U).toLinearMap ≤
      (Finset.range q).sup N := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hfg, hgdeg⟩ := decomp hq0 f
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hf
    have hsum : (Ideal.Quotient.mkₐ E U).toLinearMap f = ∑ j ∈ Finset.range q, Lj j (g j) := by
      conv_lhs => rw [hfg]
      simp [Lj, map_sum]
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj => Finset.le_sup (f := N) hj
      ⟨g j, (mem_restrictTotalDegree _ _ _).mpr ((hgdeg j).trans hf), rfl⟩
  obtain ⟨hfin, hsum⟩ := finrank_sup_le N (Finset.range q)
  unfold hilb
  calc _ ≤ Module.finrank E ↥((Finset.range q).sup N : Submodule E _) := Submodule.finrank_mono hle
    _ ≤ ∑ j ∈ Finset.range q, Module.finrank E (N j) := hsum
    _ = q * hilb V m := by simp [hN]

/-- mult.tex 117–126: a component `U` of `u⁻¹V` dominates `V`, `dim U = dim V`,
`deg U ≤ q deg V`. -/
theorem comp_props (hq0 : 0 < q) (hq : (q : E) ≠ 0) (hx : X none ∉ V)
    {U : Ideal (MvPolynomial (Option (Fin t)) E)} (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) :
    U.IsPrime ∧ U.comap (pw q) = V ∧ X none ∉ U ∧ dimN U = dimN V ∧ deg U ≤ q * deg V := by
  have h1 := compare_scaled hV hU.1.1 (c := 1) (e := q) le_rfl hq0
    (fun m => by rw [one_mul]; exact hilb_le_comp hq0 hq hx hU m)
  have h2 := compare_scaled hU.1.1 hV (c := q) (e := 1) hq0 le_rfl
    (fun m => by rw [one_mul]; exact comp_le_hilb hq0 hq hx hU m)
  have hd : dimN U = dimN V := le_antisymm h2.1 h1.1
  refine ⟨hU.1.1, comap_pw hq0 hq hx hU, X_notMem_comp hq0 hq hx hU, hd, ?_⟩
  simpa using h2.2 hd

end Components

end A167
