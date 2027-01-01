import ArticleOne.I4BasePrimitiveSeeds
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Lemmas 3.1 (`seed`) and 3.2 (`ratcriterion`) as printed

Article I, Section 3 (`normal.tex`, lines 21 to 113). The right-hand sides are here elements `R` of
`K(z)`, with the printed hypotheses on their poles, and equalities with power series are read in
`K((z))`. "The reduced fraction `A/P` is regular at the operator origin" says that the reduced
denominator of `A/P` in the fraction field of `K[X_p : p ∈ S]` does not vanish at the origin.

* `SeedAdmissible`: the hypotheses on `R` in Corollary 2.3 (`scalar`).
* `allowed_iff`: they agree with `ArticleI.AllowedRHS`, used in the development.
* `seed_existence`: Lemma 3.1, the polynomial expression of every such `R`.
* `seed_criterion`: Lemma 3.1, the criterion: existence, uniqueness and the formula
  `F = F_{(A_Θ/P)}`, for given polynomials `A_Θ`.
* `seed_printed`: both together, for the equation `P(V)F = R` of Corollary 2.3.
* `seed_injective`: Lemma 3.1, the injectivity of the seed expansion; `seed_lemma`: the whole lemma.
* `seed_example`: the example `P = X_2 + X_3` at the end of the proof.
* `ratcriterion`: Lemma 3.2.

The formula for the coefficients of `F_B = action hS B` is `CandidateI.PrincipalFamily.action_coefficients`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base MvPolynomial
open I4Base.Operators (action)
open scoped Classical LaurentSeries RatFunc

noncomputable section
namespace CandidateI.Printed

/-! ### Rational functions and power series -/

/-- The hypotheses on the right-hand side `R ∈ K(z)` in Corollary 2.3: `R` is regular at zero,
`R(0) = 0`, and all finite poles of `R` in `ℂ` are roots of unity. -/
def SeedAdmissible (R : RatFunc K) : Prop :=
  R.denom.eval 0 ≠ 0 ∧ R.num.eval 0 = 0 ∧
    ∀ w : ℂ, R.denom.eval₂ embed w = 0 → ∃ m : ℕ, 0 < m ∧ w ^ m = 1

theorem coe_poly (P : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (P : Series) =
      algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) P) :=
  RatFunc.coe_coe P

theorem series_eq_iff (f : Series) (R : RatFunc K) :
    HahnSeries.ofPowerSeries ℤ K f = algebraMap (RatFunc K) K⸨X⸩ R ↔
      Represents f R.num R.denom := by
  have dn : algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) R.denom) ≠ 0 :=
    (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
  have split : algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) R.denom) *
      algebraMap (RatFunc K) K⸨X⸩ R =
      algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) R.num) := by
    rw [← map_mul]
    congr 1
    conv_lhs => rw [← RatFunc.num_div_denom R]
    rw [RatFunc.num_div_denom R]
    conv_lhs => arg 2; rw [← RatFunc.num_div_denom R]
    exact mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
  constructor
  · intro h
    have eq : (R.denom : Series) * f = (R.num : Series) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
      rw [map_mul, coe_poly, h, split, coe_poly]
    refine ⟨fun z => ?_, eq⟩
    have zn : R.num.eval 0 = 0 := by
      have := congrArg PowerSeries.constantCoeff eq
      rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, z, zero_mul, Polynomial.coeff_zero_eq_eval_zero] at this
      exact this.symm
    obtain ⟨a, b, one⟩ := RatFunc.isCoprime_num_denom R
    have := congrArg (Polynomial.eval 0) one
    simp [z, zn] at this
  · rintro ⟨-, eq⟩
    apply mul_left_cancel₀ dn
    rw [split, ← coe_poly, ← coe_poly, ← map_mul, eq]

/-- A power series lies in `K(z) ⊂ K((z))` exactly when it belongs to `ArticleI.rational`. -/
theorem mem_rational_iff (f : Series) :
    f ∈ rational ↔ ∃ R : RatFunc K,
      HahnSeries.ofPowerSeries ℤ K f = algebraMap (RatFunc K) K⸨X⸩ R := by
  constructor
  · rintro ⟨N, D, hD, eq⟩
    have dn : D ≠ 0 := by rintro rfl; simp at hD
    refine ⟨algebraMap _ _ N / algebraMap _ _ D, ?_⟩
    have dn' : algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) D) ≠ 0 :=
      (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero dn)
    rw [map_div₀, eq_div_iff dn', ← coe_poly, ← coe_poly, ← map_mul, mul_comm, eq]
  · rintro ⟨R, h⟩
    exact ⟨_, _, (series_eq_iff f R).mp h⟩

/-- The printed hypotheses on `R` are those of `ArticleI.AllowedRHS`. -/
theorem allowed_iff {f : Series} {R : RatFunc K}
    (h : HahnSeries.ofPowerSeries ℤ K f = algebraMap (RatFunc K) K⸨X⸩ R) :
    AllowedRHS f ↔ SeedAdmissible R := by
  have rep := (series_eq_iff f R).mp h
  have value : R.denom.eval 0 * PowerSeries.constantCoeff f = R.num.eval 0 := by
    have := congrArg PowerSeries.constantCoeff rep.2
    rwa [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero] at this
  constructor
  · rintro ⟨zero, N, D, ⟨hD, eq⟩, cyc⟩
    refine ⟨rep.1, by rw [← value, zero, mul_zero], fun w hw => cyc w ?_⟩
    have dn : D ≠ 0 := by rintro rfl; simp at hD
    have dn' : algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) D) ≠ 0 :=
      (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero dn)
    have hR : R = algebraMap _ _ N / algebraMap _ _ D := by
      apply (algebraMap (RatFunc K) K⸨X⸩).injective
      rw [← h, map_div₀, eq_div_iff dn', ← coe_poly, ← coe_poly, ← map_mul, mul_comm, eq]
    obtain ⟨q, hq⟩ := (RatFunc.denom_dvd dn).mpr ⟨N, hR⟩
    rw [hq, Polynomial.eval₂_mul, hw, zero_mul]
  · rintro ⟨_, zn, cyc⟩
    exact ⟨(mul_eq_zero.mp (value.trans zn)).resolve_left rep.1, _, _, rep, cyc⟩

/-- A rational function regular at zero is a power series. -/
theorem exists_series {R : RatFunc K} (h : R.denom.eval 0 ≠ 0) :
    ∃ f : Series, HahnSeries.ofPowerSeries ℤ K f = algebraMap (RatFunc K) K⸨X⸩ R := by
  have unit : IsUnit (R.denom : Series) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
    exact isUnit_iff_ne_zero.mpr h
  obtain ⟨u, hu⟩ := unit.exists_right_inv
  exact ⟨u * (R.num : Series), (series_eq_iff _ R).mpr ⟨h, by rw [← mul_assoc, hu, one_mul]⟩⟩

/-! ### Lemma 3.1 -/

variable {S : Alphabet} {L : Labels}

/-- `A/P`, as an element of the fraction field of `K[X_p : p ∈ S]`. -/
def fraction (A P : MvPolynomial S K) : FractionRing (MvPolynomial S K) :=
  algebraMap _ _ A / algebraMap _ _ P

/-- The reduced fraction `A/P` is regular at the operator origin: its reduced denominator does not
vanish there. -/
def RegularAtOrigin (A P : MvPolynomial S K) : Prop :=
  constantCoeff (IsFractionRing.den (MvPolynomial S K) (fraction A P) : MvPolynomial S K) ≠ 0

theorem regularAtOrigin_iff {P : MvPolynomial S K} (hP : P ≠ 0) (A : MvPolynomial S K) :
    RegularAtOrigin A P ↔ ∃ B : MvPolynomial S K, constantCoeff B = 1 ∧ P ∣ B * A := by
  let F := FractionRing (MvPolynomial S K)
  let n : MvPolynomial S K := IsFractionRing.num (MvPolynomial S K) (fraction A P)
  let d : MvPolynomial S K := IsFractionRing.den (MvPolynomial S K) (fraction A P)
  have red : IsRelPrime n d := IsFractionRing.num_den_reduced _ _
  have dn : d ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial S K) _).property
  have inj := IsFractionRing.injective (MvPolynomial S K) F
  have cross : n * P = A * d := by
    apply inj
    have h : algebraMap _ F n / algebraMap _ F d = algebraMap _ F A / algebraMap _ F P :=
      IsFractionRing.mk'_num_den' _ _
    rw [map_mul, map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff _ inj).mpr dn) ((map_ne_zero_iff _ inj).mpr hP)).mp h
  change constantCoeff d ≠ 0 ↔ _
  constructor
  · intro h
    refine ⟨C (constantCoeff d)⁻¹ * d, by simp [h], C (constantCoeff d)⁻¹ * n, ?_⟩
    linear_combination (-C (constantCoeff d)⁻¹ : MvPolynomial S K) * cross
  · rintro ⟨B, one, N, eq⟩ zero
    have key : B * n = N * d := by
      apply mul_right_cancel₀ hP
      linear_combination B * cross + d * eq
    obtain ⟨q, hq⟩ := red.symm.dvd_of_dvd_mul_right (Dvd.intro_left N key.symm)
    rw [hq, map_mul, zero, zero_mul] at one
    exact zero_ne_one one

/-- **Lemma 3.1** (`seed`), second assertion: every `R` as in Corollary 2.3 is, for a finite set of
primes `T` containing the given `S` and a finite set `L` of seeds with conductors supported on `T`,
a sum `∑_Θ A_Θ(V) Θ` with polynomials `A_Θ ∈ K[X_p : p ∈ T]`. Here
`expression T L A = ∑ Θ : L, applyOp T (A Θ) Θ`. -/
theorem seed_existence (hS : PrimeSet S) (R : RatFunc K) (hR : SeedAdmissible R) :
    ∃ (T : Alphabet) (L : Labels) (A : L → MvPolynomial T K), S ⊆ T ∧ PrimeSet T ∧
      (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
      HahnSeries.ofPowerSeries ℤ K (∑ Θ : L, applyOp T (A Θ) (basisSeed Θ.val)) =
        algebraMap (RatFunc K) K⸨X⸩ R := by
  obtain ⟨f, hf⟩ := exists_series hR.1
  obtain ⟨T, L, sub, hT, cond, A, eq⟩ :=
    PrimitiveSeeds.decomposition hS ((allowed_iff hf).mpr hR)
  exact ⟨T, L, A, sub, hT, fun h mem => cond ⟨some h, mem⟩, by rw [← hf, eq]; rfl⟩

/-- **Lemma 3.1** (`seed`), third assertion: the existence and uniqueness criterion. Let `P ≠ 0` and
let `A_Θ` be polynomials. The equation `P(V) F = ∑_Θ A_Θ(V) Θ`, `F(0) = 0`, has a solution exactly
when every reduced `A_Θ/P` is regular at the operator origin. A solution is unique and equals
`F_B`, where `B_Θ` is the expansion of `A_Θ/P` at the origin. -/
theorem seed_criterion (hS : PrimeSet S) {P : MvPolynomial S K} (hP : P ≠ 0)
    (A : L → MvPolynomial S K) :
    ((∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
        applyOp S P F = ∑ Θ : L, applyOp S (A Θ) (basisSeed Θ.val)) ↔
      ∀ Θ, RegularAtOrigin (A Θ) P) ∧
    ∀ F : Series, PowerSeries.constantCoeff F = 0 →
      applyOp S P F = ∑ Θ : L, applyOp S (A Θ) (basisSeed Θ.val) →
      (∀ G : Series, PowerSeries.constantCoeff G = 0 →
        applyOp S P G = ∑ Θ : L, applyOp S (A Θ) (basisSeed Θ.val) → G = F) ∧
      ∃ B : L → RowRing S,
        (∀ Θ, RegularOperator S (B Θ) ∧ (P : RowRing S) * B Θ = A Θ) ∧ F = action hS B := by
  refine ⟨?_, fun F zF eF => ⟨fun G zG eG => ?_, ?_⟩⟩
  · rw [show (∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
        applyOp S P F = ∑ Θ : L, applyOp S (A Θ) (basisSeed Θ.val)) ↔ _ from
      primitiveCriterion hS (⟨Subtype.val, Subtype.val_injective⟩ : L ↪ Option Label) A P]
    exact forall_congr' fun Θ => (regularAtOrigin_iff hP (A Θ)).symm
  · exact uniqueness hS hP (zG.trans zF.symm) (eG.trans eF.symm)
  · exact (PrimitiveSeeds.scalarForm hS hP A F).mp ⟨zF, eF⟩

/-- **Lemma 3.1** (`seed`), second and third assertions, for the equation of Corollary 2.3 itself.
Let `0 ≠ P ∈ K[X_p : p ∈ S]` and let `R ∈ K(z)` be regular at zero with `R(0) = 0` and all finite
poles roots of unity. After enlarging `S` to `T`, `R = ∑_Θ A_Θ(V) Θ` with polynomials `A_Θ`; the
equation `P(V) F = R` has a solution `F ∈ zK[[z]]` exactly when every reduced `A_Θ/P` is regular at
the operator origin; and it is then unique and equal to `F_{(A_Θ/P)_Θ}`. -/
theorem seed_printed (hS : PrimeSet S) {P : MvPolynomial S K} (hP : P ≠ 0) (R : RatFunc K)
    (hR : SeedAdmissible R) :
    ∃ (T : Alphabet) (sub : S ⊆ T) (hT : PrimeSet T) (L : Labels) (A : L → MvPolynomial T K),
      (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
      HahnSeries.ofPowerSeries ℤ K (∑ Θ : L, applyOp T (A Θ) (basisSeed Θ.val)) =
        algebraMap (RatFunc K) K⸨X⸩ R ∧
      ((∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
          HahnSeries.ofPowerSeries ℤ K (applyOp S P F) = algebraMap (RatFunc K) K⸨X⸩ R) ↔
        ∀ Θ, RegularAtOrigin (A Θ) (widen sub P)) ∧
      ∀ F : Series, PowerSeries.constantCoeff F = 0 →
        HahnSeries.ofPowerSeries ℤ K (applyOp S P F) = algebraMap (RatFunc K) K⸨X⸩ R →
        (∀ G : Series, PowerSeries.constantCoeff G = 0 →
          HahnSeries.ofPowerSeries ℤ K (applyOp S P G) = algebraMap (RatFunc K) K⸨X⸩ R →
          G = F) ∧
        ∃ B : L → RowRing T,
          (∀ Θ, RegularOperator T (B Θ) ∧ (widen sub P : RowRing T) * B Θ = A Θ) ∧
          F = action hT B := by
  obtain ⟨T, L, A, sub, hT, cond, eq⟩ := seed_existence hS R hR
  have same (F : Series) (zF : PowerSeries.constantCoeff F = 0) :
      HahnSeries.ofPowerSeries ℤ K (applyOp S P F) = algebraMap (RatFunc K) K⸨X⸩ R ↔
        applyOp T (widen sub P) F = ∑ Θ : L, applyOp T (A Θ) (basisSeed Θ.val) := by
    rw [← eq, HahnSeries.ofPowerSeries_injective.eq_iff, widenAction hS hT sub P zF]
  obtain ⟨crit, rest⟩ := seed_criterion hT (widenNe sub hP) A
  refine ⟨T, sub, hT, L, A, cond, eq, ?_, fun F zF eF => ?_⟩
  · rw [← crit]
    exact exists_congr fun F => and_congr_right fun zF => same F zF
  · obtain ⟨uniq, form⟩ := rest F zF ((same F zF).mp eF)
    exact ⟨fun G zG eG => uniq G zG ((same G zG).mp eG), form⟩

/-- **Lemma 3.1** (`seed`), first assertion: for a finite set `L` of distinct seeds the map
`(B_Θ)_Θ ↦ ∑_{Θ,a} ([X^a]B_Θ) Θ(z^{s(a)})` from `⊕_Θ K[[X_p : p ∈ S]]` to `zK[[z]]` is injective. The
coefficient formula for `action hS B` is `CandidateI.PrincipalFamily.action_coefficients`.
Difference: the conductors need not be supported on `S`. -/
theorem seed_injective (hS : PrimeSet S) (L : Labels) :
    (∀ B : L → RowRing S, PowerSeries.constantCoeff (action hS B) = 0) ∧
      Function.Injective fun B : L → RowRing S => action hS B :=
  ⟨fun B => Operators.action_zero hS B, PrimitiveSeeds.action_injective hS⟩

/-- **Lemma 3.1** (`seed`), the three assertions together: uniqueness of the seed expansion; the polynomial
expression of every `R` as in Corollary 2.3; and the formal existence and uniqueness criterion of that
corollary for the equation `P(V) F = R`. Uses: none. -/
theorem seed_lemma (hS : PrimeSet S) :
    (∀ L : Labels, (∀ B : L → RowRing S, PowerSeries.constantCoeff (action hS B) = 0) ∧
      Function.Injective fun B : L → RowRing S => action hS B) ∧
    ∀ {P : MvPolynomial S K}, P ≠ 0 → ∀ R : RatFunc K, SeedAdmissible R →
      ∃ (T : Alphabet) (sub : S ⊆ T) (hT : PrimeSet T) (L : Labels) (A : L → MvPolynomial T K),
        (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
        HahnSeries.ofPowerSeries ℤ K (∑ Θ : L, applyOp T (A Θ) (basisSeed Θ.val)) =
          algebraMap (RatFunc K) K⸨X⸩ R ∧
        ((∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
            HahnSeries.ofPowerSeries ℤ K (applyOp S P F) = algebraMap (RatFunc K) K⸨X⸩ R) ↔
          ∀ Θ, RegularAtOrigin (A Θ) (widen sub P)) ∧
        ∀ F : Series, PowerSeries.constantCoeff F = 0 →
          HahnSeries.ofPowerSeries ℤ K (applyOp S P F) = algebraMap (RatFunc K) K⸨X⸩ R →
          (∀ G : Series, PowerSeries.constantCoeff G = 0 →
            HahnSeries.ofPowerSeries ℤ K (applyOp S P G) = algebraMap (RatFunc K) K⸨X⸩ R →
            G = F) ∧
          ∃ B : L → RowRing T,
            (∀ Θ, RegularOperator T (B Θ) ∧ (widen sub P : RowRing T) * B Θ = A Θ) ∧
            F = action hT B :=
  ⟨seed_injective hS, fun hP R hR => seed_printed hS hP R hR⟩

/-- The example at the end of the proof of Lemma 3.1: `P = X_2 + X_3` permits the numerator `P` but
excludes `X_2`. For every seed `Θ`, the equation `P(V) F = P(V) Θ` has a solution and
`P(V) F = V_2 Θ` has none. -/
theorem seed_example (Θ : Option Label) :
    let P : MvPolynomial ({2, 3} : Alphabet) K := X ⟨2, by simp⟩ + X ⟨3, by simp⟩
    (∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
      applyOp {2, 3} P F = applyOp {2, 3} P (basisSeed Θ)) ∧
    ¬ ∃ F : Series, PowerSeries.constantCoeff F = 0 ∧
      applyOp {2, 3} P F = applyOp {2, 3} (X ⟨2, by simp⟩) (basisSeed Θ) := by
  intro P
  refine ⟨⟨_, basisZero Θ, rfl⟩, fun h => ?_⟩
  have hS : PrimeSet {2, 3} := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · rw [Finset.mem_singleton.mp h]; exact Nat.prime_three
  have crit := primitiveCriterion hS (⟨fun _ : Unit => Θ, fun _ _ _ => rfl⟩)
    (fun _ : Unit => (X ⟨2, by simp⟩ : MvPolynomial ({2, 3} : Alphabet) K)) P
  obtain ⟨B, one, N, eq⟩ := crit.mp (by
    obtain ⟨F, zero, e⟩ := h
    exact ⟨F, zero, e.trans (Fintype.sum_unique fun _ : Unit =>
      applyOp {2, 3} (X ⟨2, by simp⟩) (basisSeed Θ)).symm⟩) ()
  let g : ({2, 3} : Alphabet) → Polynomial K := fun p => if p.val = 2 then Polynomial.X else -Polynomial.X
  have h2 : aeval g (X ⟨2, by simp⟩ : MvPolynomial ({2, 3} : Alphabet) K) = Polynomial.X := by
    simp [g]
  have hP : aeval g P = 0 := by simp [P, g]
  have := congrArg (aeval g) eq
  rw [map_mul, map_mul, h2, hP, zero_mul, mul_eq_zero, or_iff_left Polynomial.X_ne_zero] at this
  have ev : Polynomial.eval 0 (aeval g B) = constantCoeff B := by
    have : (Polynomial.evalRingHom (0 : K)).comp (aeval g).toRingHom = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro p; simp [g]; split_ifs <;> simp
    exact RingHom.congr_fun this B
  rw [this, one] at ev
  simp at ev

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2** (Rationality criterion; label `ratcriterion`): `F_B ∈ K(z)` if and only if
`[B] = 0`, for every vector `B` of fractions regular at the operator origin. The class `[B]` is
taken in `⊕_Θ (𝓡/A)`; `Operators.symbolClass B` is its family of components. -/
theorem ratcriterion (hS : PrimeSet S) (B : L → RowRing S) (reg : ∀ Θ, RegularOperator S (B Θ)) :
    (∃ R : RatFunc K,
      HahnSeries.ofPowerSeries ℤ K (action hS B) = algebraMap (RatFunc K) K⸨X⸩ R) ↔
      Operators.symbolClass B = 0 := by
  have h := Operators.actionCriterion hS (fun _ : Unit => B) (fun _ => reg) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h
  rw [← mem_rational_iff, h, _root_.funext_iff]
  refine forall_congr' fun Θ => ?_
  rw [Operators.symbolClass, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]

end CandidateI.Printed
