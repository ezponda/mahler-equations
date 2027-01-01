import CandidateI.Orbits.Independence
import CandidateI.PrincipalNotation

/-!
# Proposition 16.5 (`orbitcriterion`), the complete statement

`orbitcriterion` is the printed proposition: with `W = span_ℚ {ν(m) : m ∈ 𝓜}` (`orbitSpan`), if
`E_Δ ⊆ W` there is a nontrivial finite relation `∑ c_m F(z^m) ∈ K(z)`, and otherwise the two whole
families `((θ^k F)(z^m))` and `(F^{(k)}(z^m))`, `m ∈ 𝓜`, `k ≥ 0`, are algebraically independent
over `ℂ(z)`, indeed over `E(z)` for every field `E ⊇ K`. The relation involves only the terms with
`k = 0`, which are the same in both families, so the alternative is the same for both.

* `ordinary_relation`: `z^{mk} F^{(k)}(z^m) = ∑_{i ≤ k} s(k, i) (θ^i F)(z^m)`, with the
  coefficients of the falling factorial.
* `triangular_family`: a triangular change of an independent family.
* `exists_denominators`: reduced presentations of the entries of a symbol and their normalized
  least common multiple `Δ` exist, so the hypotheses describe data that every symbol has.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open BetaI
open scoped Classical

namespace CandidateI.Orbits.Criterion
noncomputable section

/-! ## A triangular change of variables -/

/-- Back substitution in a triangular system. -/
def backPoly {R ι : Type} [Field R] (a : ι × ℕ → R) (b : ι × ℕ → ℕ → R) (m : ι) (k : ℕ) :
    MvPolynomial (ι × ℕ) R :=
  C (a (m, k))⁻¹ * (X (m, k) - ∑ i : Fin k, C (b (m, k) i.val) * backPoly a b m i.val)
termination_by k
decreasing_by exact i.isLt

theorem triangular_family {R A ι : Type} [Field R] [CommRing A] [Algebra R A] {x y : ι × ℕ → A}
    (a : ι × ℕ → R) (b : ι × ℕ → ℕ → R) (nz : ∀ u, a u ≠ 0) (ind : AlgebraicIndependent R x)
    (e : ∀ u, y u = algebraMap R A (a u) * x u +
      ∑ i ∈ range u.2, algebraMap R A (b u i) * x (u.1, i)) : AlgebraicIndependent R y := by
  let F (u : ι × ℕ) : MvPolynomial (ι × ℕ) R :=
    C (a u) * X u + ∑ i ∈ range u.2, C (b u i) * X (u.1, i)
  have inv : (aeval fun u : ι × ℕ => backPoly a b u.1 u.2).comp (aeval F) =
      AlgHom.id R (MvPolynomial (ι × ℕ) R) := by
    apply algHom_ext
    rintro ⟨m, k⟩
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [F, map_add, map_mul, map_sum, aeval_C, aeval_X, algebraMap_eq]
    rw [backPoly, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (nz _), C_1, one_mul, Finset.sum_range,
      sub_add_cancel]
  have ev : (aeval x : MvPolynomial (ι × ℕ) R →ₐ[R] A).comp (aeval F) = aeval y := by
    apply algHom_ext
    intro u
    rw [AlgHom.comp_apply, aeval_X, aeval_X, e]
    simp only [F, map_add, map_mul, map_sum, aeval_C, aeval_X]
  rw [algebraicIndependent_iff]
  intro P hP
  rw [← ev, AlgHom.comp_apply] at hP
  have z := algebraicIndependent_iff.mp ind _ hP
  have t := DFunLike.congr_fun inv P
  rw [AlgHom.comp_apply, z, map_zero] at t
  exact t.symm

/-! ## Ordinary and Euler derivatives -/

theorem falling_sum (k q : ℕ) (x : K) :
    ∑ i ∈ range (k + 1), (descPochhammer K k).coeff i * ((q : K) ^ i * x) =
      (q.descFactorial k : K) * x := by
  rw [← descPochhammer_eval_eq_descFactorial, Polynomial.eval_eq_sum_range,
    descPochhammer_natDegree, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `z^{mk} F^{(k)}(z^m) = ∑_{i ≤ k} s(k, i) (θ^i F)(z^m)`. -/
theorem ordinary_relation {m : ℕ} (hm : 0 < m) (k : ℕ) (F : Series) :
    PowerSeries.X ^ (m * k) * ArticleI.V m (PowerSeries.derivative^[k] F) =
      ∑ i ∈ range (k + 1), (descPochhammer K k).coeff i • ArticleI.V m (euler i F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_X_pow_mul', map_sum]
  simp only [PowerSeries.coeff_smul, ArticleI.V, PowerSeries.coeff_mk, coeffEuler, eulerLet,
    smul_eq_mul]
  by_cases hd : m ∣ n
  · obtain ⟨q, rfl⟩ := hd
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left q hm]
    rw [falling_sum]
    by_cases hk : k ≤ q
    · rw [ite_eq_left (Nat.mul_le_mul_left m hk), ← Nat.mul_sub, ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ hm, PowerSeries.coeff_iterate_derivative,
        ← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel hk]
    · have lt := not_le.mp hk
      rw [ite_eq_right (not_le.mpr (Nat.mul_lt_mul_of_pos_left lt hm)),
        Nat.descFactorial_eq_zero_iff_lt.mpr lt, Nat.cast_zero, zero_mul]
  · simp only [hd, ite_false, mul_zero, Finset.sum_const_zero]
    by_cases h : m * k ≤ n
    · have nd : ¬ m ∣ n - m * k := fun h' =>
        hd (Nat.sub_add_cancel h ▸ dvd_add h' (dvd_mul_right m k))
      rw [ite_eq_left h, ite_eq_right nd]
    · rw [ite_eq_right h]

theorem formal_X {E : Type} [Field E] [Algebra K E] :
    (Functional.formalMap (PowerSeries.X : Series) : LaurentSeries E) =
      CoeffExtension.rationalLaurent
        (algebraMap (Polynomial E) (FractionRing (Polynomial E)) Polynomial.X) := by
  simp [Functional.formalMap, CoeffExtension.rationalLaurent, CoeffExtension.polynomialLaurent,
    CoeffExtension.extend]

/-- The two families of derivatives at the points `z^{m i}` are independent together. -/
theorem ordinary_of_euler {ι : Type} (m : ι → ℕ) (hm : ∀ i, 0 < m i) (F : Series) (E : Type)
    [Field E] [Algebra K E]
    (ind : letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
        CoeffExtension.rationalLaurent.toAlgebra
      AlgebraicIndependent (FractionRing (Polynomial E)) (fun u : ι × ℕ =>
        (Functional.formalMap (ArticleI.V (m u.1) (euler u.2 F)) : LaurentSeries E))) :
    letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    AlgebraicIndependent (FractionRing (Polynomial E)) (fun u : ι × ℕ =>
      (Functional.formalMap (ArticleI.V (m u.1) (PowerSeries.derivative^[u.2] F)) :
        LaurentSeries E)) := by
  let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
    CoeffExtension.rationalLaurent.toAlgebra
  let ξ : FractionRing (Polynomial E) := algebraMap (Polynomial E) _ Polynomial.X
  have ξ0 : ξ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) _)).mpr
    Polynomial.X_ne_zero
  refine triangular_family (fun u => (ξ ^ (m u.1 * u.2))⁻¹)
    (fun u i => (ξ ^ (m u.1 * u.2))⁻¹ * Functional.constMap ((descPochhammer K u.2).coeff i))
    (fun u => inv_ne_zero (pow_ne_zero _ ξ0)) ind ?_
  rintro ⟨i, k⟩
  have rel := congrArg (Functional.formalMap (L := E)) (ordinary_relation (hm i) k F)
  have top : (descPochhammer K k).coeff k = 1 := by
    have h := (monic_descPochhammer K k).coeff_natDegree
    rwa [descPochhammer_natDegree] at h
  rw [map_mul, map_pow, formal_X, map_sum, Finset.sum_range_succ, top, one_smul] at rel
  change algebraMap (FractionRing (Polynomial E)) (LaurentSeries E) ξ ^ (m i * k) * _ = _ at rel
  have z0 : algebraMap (FractionRing (Polynomial E)) (LaurentSeries E) ξ ^ (m i * k) ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap (FractionRing (Polynomial E))
      (LaurentSeries E)).injective).mpr ξ0)
  simp only [map_inv₀, map_pow, map_mul]
  rw [(eq_inv_mul_iff_mul_eq₀ z0).mpr rel, mul_add, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PowerSeries.smul_eq_C_mul, map_mul, PrincipalNotation.constants, mul_assoc]
  rfl

/-! ## The data of a symbol -/

variable {S : Alphabet} {L : Labels}

/-- Every symbol has reduced presentations `num j / den j`, and their denominators have a least
common multiple `Δ` with `Δ(0) = 1`. -/
theorem exists_denominators (B : L → RowRing S) (reg : ∀ j, RegularOperator S (B j)) :
    ∃ (den num : L → MvPolynomial S K) (Δ : MvPolynomial S K),
      (∀ j, (den j : RowRing S) * B j = num j) ∧ (∀ j, IsRelPrime (den j) (num j)) ∧
      (∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C) ∧ constantCoeff Δ = 1 := by
  have one (j : L) : ∃ den num : MvPolynomial S K, (den : RowRing S) * B j = num ∧
      IsRelPrime den num ∧ constantCoeff den ≠ 0 := by
    obtain ⟨N, D, h, eq⟩ := reg j
    have D0 : D ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨d, n, c, rel, hd, hn⟩ := UniqueFactorizationMonoid.exists_reduced_factors D D0 N
    have c0 : (c : RowRing S) ≠ 0 := by
      intro z
      apply D0
      rw [← hd, MvPolynomial.coe_injective S K (z.trans MvPolynomial.coe_zero.symm), zero_mul]
    refine ⟨d, n, ?_, rel, fun z => ?_⟩
    · apply mul_left_cancel₀ c0
      rw [← mul_assoc, ← MvPolynomial.coe_mul, hd, eq, ← hn, MvPolynomial.coe_mul]
    · rw [← hd, map_mul, z, mul_zero] at h
      exact zero_ne_one h
  choose den num eq red h0 using one
  obtain ⟨Δ, unit, div, least, _⟩ := Forms.exists_lcm den h0
  exact ⟨den, num, Δ, eq, red, fun C => ⟨least C, fun h j => (div j).trans h⟩, unit⟩

/-! ## The proposition -/

/-- `W = span_ℚ {ν(m) : m ∈ 𝓜}`, with `ν(m) = (ν_p(m))_{p ∈ S}`. -/
def orbitSpan (S : Alphabet) (M : Submonoid ℕ) : Submodule ℚ (S → ℚ) :=
  Submodule.span ℚ (Set.range fun (m : M) (p : S) => ((m : ℕ).factorization p : ℚ))

theorem orbitSpan_eq (hs : PrimeSet S) (M : Submonoid ℕ)
    (hM : ∀ m ∈ M, m ∈ Nat.factoredNumbers S) :
    orbitSpan S M = Submodule.span ℚ
      (Width.vec '' ((expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S))) := by
  unfold orbitSpan
  congr 1
  apply Set.ext
  intro v
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨g, hg⟩ := indexCovers hs (Nat.pos_of_ne_zero (hM m m.2).1)
      (Nat.primeFactors_subset_of_mem_factoredNumbers (hM m m.2))
    refine ⟨g, show index S g ∈ M by rw [hg]; exact m.2, ?_⟩
    funext p
    change _ = ((m : ℕ).factorization p : ℚ)
    rw [← hg, indexFactor hs]
    rfl
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨index S g, hg⟩, ?_⟩
    funext p
    change ((index S g).factorization p : ℚ) = _
    rw [indexFactor hs]
    rfl

/-- **Proposition 16.5** (Orbit criterion; label `orbitcriterion`). `F = F_B`, `den j` and `num j`
are the reduced presentations of the entries of `B`, `Δ` is the least common multiple of the
denominators with `Δ(0) = 1`, and `𝓜` is a multiplicative submonoid of `M_S`. Every symbol has
such data (`exists_denominators`). The first clause is the relation when `E_Δ ⊆ W`. In the second
the base field is `E(z)`; the paper has `E = ℂ`.
Uses: none.
Difference: the relation is stated once. It has only the terms `F(z^m)`, which belong to both
families. -/
theorem orbitcriterion (hs : PrimeSet S) (B : L → RowRing S) (den num : L → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (Δ : MvPolynomial S K) (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (unit : constantCoeff Δ = 1) (M : Submonoid ℕ)
    (hM : ∀ m ∈ M, m ∈ Nat.factoredNumbers S) :
    ((∀ a ∈ Δ.support, (fun p : S => (a p : ℚ)) ∈ orbitSpan S M) →
      ∃ c : M →₀ K, c ≠ 0 ∧
        (c.sum fun m x => x • ArticleI.V m (action hs B)) ∈ rational) ∧
    ((¬ ∀ a ∈ Δ.support, (fun p : S => (a p : ℚ)) ∈ orbitSpan S M) →
      ∀ (E : Type) [Field E] [Algebra K E],
        letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
          CoeffExtension.rationalLaurent.toAlgebra
        AlgebraicIndependent (FractionRing (Polynomial E)) (fun u : M × ℕ =>
          (Functional.formalMap (ArticleI.V u.1 (euler u.2 (action hs B))) :
            LaurentSeries E)) ∧
        AlgebraicIndependent (FractionRing (Polynomial E)) (fun u : M × ℕ =>
          (Functional.formalMap (ArticleI.V u.1 (PowerSeries.derivative^[u.2] (action hs B))) :
            LaurentSeries E))) := by
  have lift (m : M) : ∃ g : Expn S, index S g = m :=
    indexCovers hs (Nat.pos_of_ne_zero (hM m m.2).1)
      (Nat.primeFactors_subset_of_mem_factoredNumbers (hM m m.2))
  choose e he using lift
  have inj : Function.Injective e := fun m n h =>
    Subtype.ext ((he m).symm.trans ((congrArg (index S) h).trans (he n)))
  rw [orbitSpan_eq hs M hM]
  constructor
  · intro h
    obtain ⟨l, l0, lG, rat⟩ := orbit_relation hs B den num eq red Δ lcm unit (expMonoid M) h
    have bij : Set.BijOn e (e ⁻¹' ↑l.support) ↑l.support := by
      refine ⟨fun _ h => h, inj.injOn, fun g hg => ?_⟩
      have hgM : index S g ∈ M := lG hg
      have : e ⟨index S g, hgM⟩ = g := indexInj hs (he ⟨index S g, hgM⟩)
      exact ⟨⟨index S g, hgM⟩, by rw [Set.mem_preimage, this]; exact hg, this⟩
    refine ⟨Finsupp.comapDomain e l bij.injOn,
      fun z => l0 (Finsupp.eq_zero_of_comapDomain_eq_zero e l bij z), ?_⟩
    have s := Finsupp.sum_comapDomain e l
      (fun g x => x • ArticleI.V (index S g) (action hs B)) bij
    have same : ((fun (g : Expn S) (x : K) => x • ArticleI.V (index S g) (action hs B)) ∘ e) =
        fun (m : M) (x : K) => x • ArticleI.V m (action hs B) := by
      funext m x
      simp only [Function.comp_apply, he]
    rw [same] at s
    rw [s]
    exact rat
  · intro h E _ _
    let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    have all := Independence.euler_orbit hs B den num eq red lcm unit
      (Submodule.span ℚ (Width.vec '' ((expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S)))) h
      ((expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S))
      (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩) E
    let ε : M × ℕ → ((expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S)) × ℕ := fun u =>
      (⟨e u.1, show index S (e u.1) ∈ M by rw [he]; exact u.1.2⟩, u.2)
    have εinj : Function.Injective ε := by
      intro u v h
      have h1 := congrArg (fun w => w.1.val) h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (inj h1) h2
    have eul := all.comp ε εinj
    have same : ((fun u : ((expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S)) × ℕ =>
        (Functional.formalMap (ArticleI.V (index S u.1.val) (euler u.2 (action hs B))) :
          LaurentSeries E)) ∘ ε) = fun u : M × ℕ =>
        (Functional.formalMap (ArticleI.V u.1 (euler u.2 (action hs B))) : LaurentSeries E) := by
      funext u
      simp only [Function.comp_apply, ε, he]
    rw [same] at eul
    exact ⟨eul, ordinary_of_euler (fun m : M => (m : ℕ))
      (fun m => Nat.pos_of_ne_zero (hM m m.2).1) _ E eul⟩

end
end CandidateI.Orbits.Criterion
