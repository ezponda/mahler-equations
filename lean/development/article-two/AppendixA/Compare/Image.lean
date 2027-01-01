import AppendixA.Compare.Rotation

/-!
# Run 167 · Lemma A.2: the image `W` of a component `U` (mult.tex 128–159)

`W` is the kernel of `v^* : C[x, Y] → Frac(C[U])`, `x ↦ s̄`, `Y ↦ num(s̄, Ȳ)/d(s̄)` (`Wc`); it is
the ideal of the closure of `v(U ∩ {d ≠ 0})`. For `deg G ≤ m`, `liftQ m G` is the polynomial
`d(s)^m G(s, num/d)`; it has degree `≤ Δ m` (`liftQ_deg`), restricts to `d̄^m v^*(G)` on `U`
(`liftQ_ι`), and along the arc `β` equals `d(s)^m G(s, y(s))` (`liftQ_arc`). Hence
`h_W(m) ≤ h_U(Δ m)` (`hilb_W_le`) and `μ(W) ≥ μ(V)` (`mu_le_mu_W`).
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

variable {E : Type u} [Field E] {t : ℕ}

/-- `d(s)` on the source. -/
def dS (d : Polynomial E) : MvPolynomial (Option (Fin t)) E := Polynomial.aeval (X none) d

lemma totalDegree_dS (d : Polynomial E) : (dS (t := t) d).totalDegree ≤ d.natDegree := by
  rw [dS, Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

lemma aeval_dS (z : Option (Fin t) → PowerSeries E) (hz : z none = PowerSeries.X)
    (d : Polynomial E) : aeval z (dS d) = (d : PowerSeries E) := by
  rw [dS, ← Polynomial.aeval_algHom_apply, aeval_X, hz, ← Polynomial.coe_X]
  have h := Polynomial.aeval_algebraMap_apply (PowerSeries E) (Polynomial.X : Polynomial E) d
  rw [Polynomial.aeval_X_left_apply] at h
  exact h

lemma order_coe_d {d : Polynomial E} (hd : d.coeff 0 ≠ 0) : (d : PowerSeries E).order = 0 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  exact ⟨by rwa [Polynomial.coeff_coe], fun i hi => absurd hi (Nat.not_lt_zero _)⟩

lemma sub_notMem_of_mu {y : Fin t → PowerSeries E} {V : Ideal (MvPolynomial (Option (Fin t)) E)}
    (hμ : 1 < mu (arcOf y) V) (b : E) : X none - C b ∉ V := by
  intro h
  have h1 := mu_le_nu (arcOf y) h
  have h2 := PowerSeries.order_le (φ := aeval (arcOf y) (X none - C b)) 1
    (by simp [arcOf, map_sub, PowerSeries.coeff_X])
  have h3 : mu (arcOf y) V ≤ 1 := by
    refine h1.trans ?_
    simpa [nu] using h2
  exact absurd h3 (not_le.mpr hμ)

/-- `d(s̄) ≠ 0` on every component: otherwise `x` is constant on `V` (mult.tex 75–77, 129). -/
lemma dS_notMem [IsAlgClosed E] {q : ℕ} (hq0 : 0 < q) (hq : (q : E) ≠ 0)
    {y : Fin t → PowerSeries E} {V : Ideal (MvPolynomial (Option (Fin t)) E)} [V.IsPrime]
    (hμ : 1 < mu (arcOf y) V) {U : Ideal (MvPolynomial (Option (Fin t)) E)}
    (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) {d : Polynomial E} (hd : d ≠ 0) :
    dS d ∉ U := by
  have hx : X none ∉ V := by simpa using sub_notMem_of_mu hμ 0
  intro hdU
  have hdS : dS (t := t) d = C d.leadingCoeff * (d.roots.map fun a => X none - C a).prod := by
    conv_lhs => rw [dS, (IsAlgClosed.splits d).eq_prod_roots]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, algebraMap_eq]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [Polynomial.aeval_X, Polynomial.aeval_C]
  have hCU : C d.leadingCoeff ∉ U := by
    intro h
    apply hU.1.1.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : C d.leadingCoeff⁻¹ * C d.leadingCoeff ∈ U := U.mul_mem_left _ h
    rwa [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hd), C_1] at h1
  rw [hdS] at hdU
  have hprod := (hU.1.1.mem_or_mem hdU).resolve_left hCU
  obtain ⟨p, hp, hpU⟩ := (hU.1.1.multiset_prod_mem_iff_exists_mem _).mp hprod
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (X none : MvPolynomial (Option (Fin t)) E) (C a) q
  have hqU : X none ^ q - C a ^ q ∈ U := by rw [hc]; exact U.mul_mem_right _ hpU
  apply sub_notMem_of_mu hμ (a ^ q)
  rw [← comap_pw hq0 hq hx hU, Ideal.mem_comap, map_sub, pw_X_none, pw_C, map_pow]
  exact hqU

/-! ## `v^*` on a component -/

section Image

variable (U : Ideal (MvPolynomial (Option (Fin t)) E)) [U.IsPrime] (d : Polynomial E)
  (num : Fin t → MvPolynomial (Option (Fin t)) E)

/-- `ι` as an algebra map. -/
def ιA : MvPolynomial (Option (Fin t)) E →ₐ[E] FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
  (IsScalarTower.toAlgHom E (MvPolynomial (Option (Fin t)) E ⧸ U) _).comp (Ideal.Quotient.mkₐ E U)

omit [U.IsPrime] in
lemma ιA_apply (F : MvPolynomial (Option (Fin t)) E) : ιA U F = ι U F := rfl

omit [U.IsPrime] in
lemma ι_C (c : E) : ι U (C c : MvPolynomial (Option (Fin t)) E) =
    algebraMap E (FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U)) c := by
  rw [← ιA_apply, ← algebraMap_eq, AlgHom.commutes]

/-- `v^*` into the function field of `U`. -/
def ψ : MvPolynomial (Option (Fin t)) E →ₐ[E] FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
  aeval fun i => Option.elim i (ι U (X none)) (fun j => ι U (num j) / ι U (dS d))

/-- `I(W)`. -/
def Wc : Ideal (MvPolynomial (Option (Fin t)) E) := RingHom.ker (ψ U d num)

instance Wc_isPrime : (Wc U d num).IsPrime := RingHom.ker_isPrime _

lemma ψ_monomial (e : Option (Fin t) →₀ ℕ) (c : E) :
    ψ U d num (monomial e c) = algebraMap E _ c *
      (ι U (X none) ^ e none * ∏ j : Fin t, (ι U (num j) / ι U (dS d)) ^ e (some j)) := by
  rw [monomial_split]
  simp only [ψ, map_mul, map_pow, map_prod, aeval_X, aeval_C, Option.elim]

/-- `Σ_j e(Y_j)`. -/
def bsum (e : Option (Fin t) →₀ ℕ) : ℕ := ∑ j : Fin t, e (some j)

/-- `d(s)^m G(s, num/d)` as a polynomial, for `deg G ≤ m`. -/
def liftQ (m : ℕ) (G : MvPolynomial (Option (Fin t)) E) : MvPolynomial (Option (Fin t)) E :=
  ∑ e ∈ G.support, C (G.coeff e) *
    (X none ^ e none * (∏ j : Fin t, num j ^ e (some j)) * dS d ^ (m - bsum e))

omit [U.IsPrime] in
lemma size_le {m : ℕ} {G : MvPolynomial (Option (Fin t)) E} (hG : G.totalDegree ≤ m)
    {e : Option (Fin t) →₀ ℕ} (he : e ∈ G.support) : e none + bsum e ≤ m := by
  have h := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  exact h.trans hG

omit [U.IsPrime] in
lemma liftQ_deg {Δ : ℕ} (hnum : ∀ j, (num j).totalDegree ≤ Δ) (hdΔ : d.natDegree + 1 ≤ Δ)
    {m : ℕ} {G : MvPolynomial (Option (Fin t)) E} (hG : G.totalDegree ≤ m) :
    (liftQ d num m G).totalDegree ≤ Δ * m := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h1 : (X none ^ e none * (∏ j : Fin t, num j ^ e (some j)) * dS d ^ (m - bsum e)).totalDegree
      ≤ e none + Δ * bsum e + (Δ - 1) * (m - bsum e) := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add ?_ ?_)) ?_)
    · rw [totalDegree_X_pow]
    · refine (totalDegree_finsetProd _ _).trans ?_
      rw [bsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans
        (by rw [Nat.mul_comm Δ]; exact Nat.mul_le_mul_left _ (hnum j))
    · refine (totalDegree_pow _ _).trans ?_
      rw [Nat.mul_comm (Δ - 1)]
      exact Nat.mul_le_mul_left _ ((totalDegree_dS d).trans (by omega))
  refine h1.trans ?_
  have h2 := size_le hG he
  obtain ⟨r, hr⟩ : ∃ r, m = e none + bsum e + r := ⟨m - (e none + bsum e), by omega⟩
  rw [hr, show e none + bsum e + r - bsum e = e none + r by omega]
  obtain ⟨δ, rfl⟩ : ∃ δ, Δ = δ + 1 := ⟨Δ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

lemma liftQ_ι (hD : dS d ∉ U) {m : ℕ} {G : MvPolynomial (Option (Fin t)) E}
    (hG : G.totalDegree ≤ m) :
    ι U (liftQ d num m G) = ι U (dS d) ^ m * ψ U d num G := by
  have hD' : ι U (dS d) ≠ 0 := by rwa [Ne, ι_eq_zero]
  conv_rhs => rw [G.as_sum]
  rw [liftQ, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hb : bsum e ≤ m := by have := size_le hG he; omega
  rw [ψ_monomial, map_mul, ι_C]
  simp only [map_mul, map_pow, map_prod]
  have hp : ∏ j : Fin t, (ι U (num j) / ι U (dS d)) ^ e (some j) =
      (∏ j : Fin t, ι U (num j) ^ e (some j)) / ι U (dS d) ^ bsum e := by
    rw [bsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    simp [div_pow]
  rw [hp, pow_sub₀ _ hD' hb]
  ring

omit [U.IsPrime] in
lemma liftQ_arc {q : ℕ} (hq : q ≠ 0) (y : Fin t → PowerSeries E)
    (hy : ∀ j, aeval (arcS q hq y) (num j) = (d : PowerSeries E) * y j)
    {m : ℕ} {G : MvPolynomial (Option (Fin t)) E} (hG : G.totalDegree ≤ m) :
    aeval (arcS q hq y) (liftQ d num m G) = (d : PowerSeries E) ^ m * aeval (arcOf y) G := by
  conv_rhs => rw [G.as_sum]
  rw [liftQ, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hb : bsum e ≤ m := by have := size_le hG he; omega
  rw [monomial_split]
  simp only [map_mul, map_pow, map_prod, aeval_C, aeval_X, hy,
    aeval_dS (arcS q hq y) rfl d]
  have hprod : ∏ j : Fin t, ((d : PowerSeries E) * y j) ^ e (some j) =
      (d : PowerSeries E) ^ bsum e * ∏ j : Fin t, y j ^ e (some j) := by
    rw [bsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp [mul_pow]
  have hpow : (d : PowerSeries E) ^ m = (d : PowerSeries E) ^ bsum e * (d : PowerSeries E) ^ (m - bsum e) := by
    rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [hprod, hpow]
  simp only [arcS, arcOf, Option.elim]
  ring

/-- mult.tex 140–146: `h_W(m) ≤ h_U(Δ m)`. -/
theorem hilb_W_le {Δ : ℕ} (hnum : ∀ j, (num j).totalDegree ≤ Δ) (hdΔ : d.natDegree + 1 ≤ Δ)
    (hD : dS d ∉ U) (m : ℕ) : hilb (Wc U d num) m ≤ hilb U (Δ * m) := by
  have hD' : ι U (dS d) ≠ 0 := by rwa [Ne, ι_eq_zero]
  let L : MvPolynomial (Option (Fin t)) E →ₗ[E] FractionRing (MvPolynomial (Option (Fin t)) E ⧸ U) :=
    LinearMap.mulLeft E (ι U (dS d) ^ m) ∘ₗ (ψ U d num).toLinearMap
  unfold hilb
  rw [finrank_map_eq_of_ker_eq (Ideal.Quotient.mkₐ E (Wc U d num)).toLinearMap L ?_,
    finrank_map_eq_of_ker_eq (Ideal.Quotient.mkₐ E U).toLinearMap (ιA U).toLinearMap ?_]
  · apply Submodule.finrank_mono
    rintro _ ⟨G, hG, rfl⟩
    have hG' := (mem_restrictTotalDegree _ _ _).mp hG
    refine ⟨liftQ d num m G, (mem_restrictTotalDegree _ _ _).mpr (liftQ_deg d num hnum hdΔ hG'), ?_⟩
    simp only [L, AlgHom.toLinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, ιA_apply]
    exact liftQ_ι U d num hD hG'
  · ext F
    simp [ιA_apply, ι_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  · ext G
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply]
    rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hD')]
    exact ⟨fun h => RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp h),
      fun h => Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr h)⟩

end Image

/-- mult.tex 148–159: `μ(W) ≥ μ(V)`. -/
theorem mu_le_mu_W [IsAlgClosed E] {q : ℕ} (hq0 : 0 < q) (hq : (q : E) ≠ 0)
    {y : Fin t → PowerSeries E} {V : Ideal (MvPolynomial (Option (Fin t)) E)} [V.IsPrime]
    (hμ : 1 < mu (arcOf y) V) {U : Ideal (MvPolynomial (Option (Fin t)) E)}
    (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) {d : Polynomial E} (hd0 : d.coeff 0 ≠ 0)
    (num : Fin t → MvPolynomial (Option (Fin t)) E)
    (hy : ∀ j, aeval (arcS q hq0.ne' y) (num j) = (d : PowerSeries E) * y j) :
    have := hU.1.1
    mu (arcOf y) V ≤ mu (arcOf y) (Wc U d num) := by
  intro hUp
  have hx : X none ∉ V := by simpa using sub_notMem_of_mu hμ 0
  have hd : d ≠ 0 := fun h => hd0 (by rw [h, Polynomial.coeff_zero])
  have hD := dS_notMem hq0 hq hμ hU hd
  rw [le_mu_iff]
  intro G hG
  have hQU : liftQ d num G.totalDegree G ∈ U := by
    rw [← ι_eq_zero U, liftQ_ι U d num hD le_rfl, (RingHom.mem_ker).mp hG, mul_zero]
  have h := mu_le_order hq0 hq y hx hU hQU
  rw [liftQ_arc d num hq0.ne' y hy le_rfl, PowerSeries.order_mul, PowerSeries.order_pow,
    order_coe_d hd0, smul_zero, zero_add] at h
  exact h

end A167
