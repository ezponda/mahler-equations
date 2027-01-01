import CandidateI.Trace.Recognize
import CandidateI.Trace.SlopeReduced
import CandidateI.Trace.Entries

/-!
# The bound of Proposition 9.3 (a) is attained

Article I, `thin.tex`, end of the proof of Proposition `thintest`. Let `v_1, …, v_κ` be distinct
primitive vectors with vanishing `p`-entry. The sum of the `1/(1 - X^{v_i})` has its support on the
rays through the `v_i`; its trace at `p` consists of the `κ` points `x(s(v_i))`; its reduced
denominator is `∏_i (1 - X^{v_i})`, which has the `κ` irreducible factors `1 - X^{v_i}`.

* `irreducible_binomial`: `1 - X^v` is irreducible for a primitive `v`.
* `attained`: the assertions above. The number of connected components of the trace is `κ`.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Trace.Attained
noncomputable section

open CandidateI.Trace.Directions CandidateI.Trace.Components CandidateI.Trace.Recognize
open CandidateI.Trace.Rays CandidateI.Trace.Cones CandidateI.Trace.Entries

variable {S : Alphabet}

/-! ### The polynomials `1 - X^v` -/

/-- `1 - X^v`. -/
def binomial (v : S →₀ ℕ) : MvPolynomial S K := 1 - monomial v (1 : K)

theorem binomial_exponent {v b : S →₀ ℕ} (h : (binomial v).coeff b ≠ 0) : b = 0 ∨ b = v := by
  by_contra hcon
  rw [not_or] at hcon
  apply h
  rw [binomial, coeff_sub, coeff_one, coeff_monomial, ite_eq_right (Ne.symm hcon.1),
    ite_eq_right (Ne.symm hcon.2), sub_zero]

theorem binomial_top {v : S →₀ ℕ} (hv : v ≠ 0) : (binomial v).coeff v ≠ 0 := by
  rw [binomial, coeff_sub, coeff_one, coeff_monomial, ite_eq_right hv.symm, ite_eq_left rfl,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem binomial_origin {v : S →₀ ℕ} (hv : v ≠ 0) : constantCoeff (binomial v) = 1 := by
  rw [binomial, map_sub, map_one, constantCoeff_monomial, ite_eq_right hv, sub_zero]

theorem binomial_ne {v : S →₀ ℕ} (hv : v ≠ 0) : binomial v ≠ 0 := fun h =>
  binomial_top hv (by rw [h]; rfl)

/-- The form `a ↦ v_l a_ℓ - v_ℓ a_l`, which vanishes at `v`. -/
def minor (v : S →₀ ℕ) (l ℓ : S) : (S →₀ ℕ) →+ ℝ where
  toFun a := (v l : ℝ) * a ℓ - v ℓ * a l
  map_zero' := by simp
  map_add' a b := by
    simp only [Finsupp.add_apply, Nat.cast_add]
    ring

theorem minor_apply (v : S →₀ ℕ) (l ℓ : S) (a : S →₀ ℕ) :
    minor v l ℓ a = (v l : ℝ) * a ℓ - v ℓ * a l := rfl

/-- The exponents of a factor of `1 - X^v` are multiples of the primitive vector `v`. -/
theorem factor_exponents {v : S →₀ ℕ} (hv : Primitive v) {P G : MvPolynomial S K}
    (eq : binomial v = P * G) : ∀ b, P.coeff b ≠ 0 → ∃ n : ℕ, b = n • v := by
  have hG : G.coeff 0 ≠ 0 := by
    intro h
    have h1 := binomial_origin hv.ne_zero
    rw [eq, map_mul, constantCoeff_eq G, h, mul_zero] at h1
    exact zero_ne_one h1
  intro b hb
  obtain ⟨l, hl⟩ := hv.exists_ne
  refine multiple_of_primitive hv hl fun ℓ => ?_
  have vanish : ∀ l ℓ : S, ∀ c, (P * G).coeff c ≠ 0 → minor v l ℓ c ≤ 0 := by
    intro l ℓ c hc
    rw [← eq] at hc
    have h0 : minor v l ℓ c = 0 := by
      rcases binomial_exponent hc with h | h
      · rw [h, map_zero]
      · rw [h, minor_apply]
        ring
    exact h0.le
  have h1 := SlopeReduced.factor_nonpos (minor v l ℓ) hG (vanish l ℓ) b hb
  have h2 := SlopeReduced.factor_nonpos (minor v ℓ l) hG (vanish ℓ l) b hb
  rw [minor_apply] at h1 h2
  have h3 : (v l : ℝ) * b ℓ = b l * v ℓ := by linarith
  exact_mod_cast h3

/-- `1 - X^v` is irreducible for a primitive vector `v`. -/
theorem irreducible_binomial {v : S →₀ ℕ} (hv : Primitive v) : Irreducible (binomial v) := by
  obtain ⟨l, hl⟩ := hv.exists_ne
  have hv0 := hv.ne_zero
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun P R eq => ?_⟩
  · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    apply binomial_top hv0
    rw [hc, coeff_C, ite_eq_right hv0.symm]
  · by_cases hP : IsUnit P
    · exact Or.inl hP
    right
    have hprod : constantCoeff P * constantCoeff R = 1 := by
      rw [← map_mul, ← eq, binomial_origin hv0]
    have hne : constantCoeff P * constantCoeff R ≠ 0 := by
      rw [hprod]
      exact one_ne_zero
    have hP0 : P.coeff 0 ≠ 0 := by
      rw [← constantCoeff_eq]
      exact left_ne_zero_of_mul hne
    have hR0 : R.coeff 0 ≠ 0 := by
      rw [← constantCoeff_eq]
      exact right_ne_zero_of_mul hne
    obtain ⟨lam, hlam, T, hT⟩ := exists_binomial hP hP0 hv0 (factor_exponents hv eq)
    set W : MvPolynomial S K := 1 - C lam * monomial v (1 : K) with hW
    have eq2 : binomial v = W * (T * R) := by rw [eq, hT, mul_assoc]
    have ne2 : W * (T * R) ≠ 0 := by
      rw [← eq2]
      exact binomial_ne hv0
    have hTR : T * R ≠ 0 := right_ne_zero_of_mul ne2
    have hWv : W.coeff v ≠ 0 := by
      rw [hW, coeff_sub, coeff_one, coeff_C_mul, coeff_monomial, ite_eq_right hv0.symm,
        ite_eq_left rfl, mul_one, zero_sub]
      exact neg_ne_zero.mpr hlam
    have d1 : degreeOf l (binomial v) = degreeOf l W + degreeOf l (T * R) := by
      rw [eq2]
      exact degreeOf_mul_eq (left_ne_zero_of_mul ne2) hTR
    have d2 : degreeOf l (binomial v) ≤ v l := by
      refine degreeOf_le_iff.mpr fun m hm => ?_
      rcases binomial_exponent (mem_support_iff.mp hm) with h | h
      · rw [h]
        exact Nat.zero_le _
      · rw [h]
    have d3 : v l ≤ degreeOf l W := monomial_le_degreeOf l (mem_support_iff.mpr hWv)
    have d4 : degreeOf l (T * R) = degreeOf l T + degreeOf l R :=
      degreeOf_mul_eq (left_ne_zero_of_mul hTR) (right_ne_zero_of_mul hTR)
    have d5 : degreeOf l R = 0 := by omega
    have constant : R = C (R.coeff 0) := by
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [coeff_C]
      split
      · rename_i h
        rw [h]
      · rename_i h
        by_contra hm
        obtain ⟨n, rfl⟩ := factor_exponents hv (eq.trans (mul_comm P R)) m hm
        have h1 := monomial_le_degreeOf l (mem_support_iff.mpr hm)
        rw [d5, Finsupp.smul_apply, smul_eq_mul, Nat.le_zero, mul_eq_zero] at h1
        exact h (by rw [h1.resolve_right hl, zero_smul])
    rw [constant]
    exact (isUnit_iff_ne_zero.mpr hR0).map C

/-- Primitive vectors with a common multiple relation are equal. -/
theorem eq_of_multiple {v w : S →₀ ℕ} (hv : Primitive v) {n : ℕ} (h : v = n • w) : v = w := by
  have hn : n ∣ 1 := by
    have h1 : n ∣ (Finset.univ : Finset S).gcd (fun ℓ => v ℓ) :=
      Finset.dvd_gcd fun ℓ _ => ⟨w ℓ, by rw [h, Finsupp.smul_apply, smul_eq_mul]⟩
    rwa [show (Finset.univ : Finset S).gcd (fun ℓ => v ℓ) = 1 from hv] at h1
  rw [h, Nat.dvd_one.mp hn, one_smul]

theorem eq_of_dvd {v w : S →₀ ℕ} (hv : Primitive v) (hw : Primitive w)
    (h : binomial v ∣ binomial w) : v = w := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨n, hn⟩ := factor_exponents hw hG v (binomial_top hv.ne_zero)
  exact eq_of_multiple hv hn

/-- Associated polynomials with value `1` at the origin are equal. -/
theorem eq_of_associated {P R : MvPolynomial S K} (h : Associated P R) (hP : constantCoeff P = 1)
    (hR : constantCoeff R = 1) : P = R := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, -, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have h1 := congrArg constantCoeff hu
  rw [map_mul, hP, hR, huc, constantCoeff_C, one_mul] at h1
  rw [← hu, huc, h1, C_1, mul_one]

theorem restrict_binomial {pS : S} {v : S →₀ ℕ} (hp : v pS = 0) :
    restrictP pS (binomial v) = binomial v := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_restrictP]
  by_cases he : e pS = 0
  · rw [ite_eq_left he]
  · rw [ite_eq_right he]
    by_contra hne
    rcases binomial_exponent (Ne.symm hne) with rfl | rfl
    · exact he rfl
    · exact he hp

/-! ### The sum of the `1/(1 - X^{v_i})` -/

section Family
variable {κ : ℕ} {v : Fin κ → S →₀ ℕ}

/-- `∑_i 1/(1 - X^{v_i})`. -/
def raySum (v : Fin κ → S →₀ ℕ) : RowRing S := ∑ i, geo fun _ : Fin 1 => v i

/-- `∏_i (1 - X^{v_i})`. -/
def denominator (v : Fin κ → S →₀ ℕ) : MvPolynomial S K := ∏ i, binomial (v i)

/-- `∑_i ∏_{j ≠ i} (1 - X^{v_j})`. -/
def numerator (v : Fin κ → S →₀ ℕ) : MvPolynomial S K := ∑ i, ∏ j ∈ univ.erase i, binomial (v j)

theorem denominator_mul (hv : ∀ i, v i ≠ 0) :
    ((denominator v : MvPolynomial S K) : RowRing S) * raySum v = (numerator v : RowRing S) := by
  have e1 : ((numerator v : MvPolynomial S K) : RowRing S) =
      ∑ i, ((∏ j ∈ univ.erase i, binomial (v j) : MvPolynomial S K) : RowRing S) :=
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom _ _
  rw [e1, raySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : (denominator v : MvPolynomial S K) =
      binomial (v i) * ∏ j ∈ univ.erase i, binomial (v j) :=
    (Finset.mul_prod_erase univ (fun j => binomial (v j)) (mem_univ i)).symm
  have e3 : ((binomial (v i) : MvPolynomial S K) : RowRing S) =
      1 - MvPowerSeries.monomial (v i) (1 : K) := by
    have h : ((binomial (v i) : MvPolynomial S K) : RowRing S) =
        ((1 : MvPolynomial S K) : RowRing S) - ((monomial (v i) (1 : K) : MvPolynomial S K)) :=
      map_sub MvPolynomial.coeToMvPowerSeries.ringHom _ _
    rw [h, MvPolynomial.coe_one, MvPolynomial.coe_monomial]
  have e4 : ((binomial (v i) : MvPolynomial S K) : RowRing S) * (geo fun _ : Fin 1 => v i) = 1 := by
    have h := geo_mul (S := S) (e := fun _ : Fin 1 => v i) fun _ => hv i
    rw [Fin.sum_univ_one] at h
    rw [e3, mul_comm]
    exact h
  rw [e2, MvPolynomial.coe_mul]
  linear_combination
    ((∏ j ∈ univ.erase i, binomial (v j) : MvPolynomial S K) : RowRing S) * e4

/-- The fraction is reduced. -/
theorem denominator_reduced (prim : ∀ i, Primitive (v i)) (inj : Function.Injective v) :
    IsRelPrime (numerator v) (denominator v) := by
  show IsRelPrime (numerator v) (∏ i, binomial (v i))
  refine IsRelPrime.prod_right fun i _ d h1 h2 => ?_
  have irr := irreducible_binomial (prim i)
  rcases irr.dvd_iff.mp h2 with u | ass
  · exact u
  · exfalso
    have hN : binomial (v i) ∣ numerator v := ass.dvd.trans h1
    have others : binomial (v i) ∣
        ∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, binomial (v j) :=
      Finset.dvd_sum fun k hk => Finset.dvd_prod_of_mem (fun j => binomial (v j))
        (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, mem_univ i⟩)
    have parts : numerator v = (∏ j ∈ univ.erase i, binomial (v j)) +
        ∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, binomial (v j) :=
      (Finset.add_sum_erase univ (fun k => ∏ j ∈ univ.erase k, binomial (v j)) (mem_univ i)).symm
    rw [parts] at hN
    have hown := (dvd_add_left others).mp hN
    have prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp irr
    obtain ⟨j, hj, hij⟩ := prime.exists_mem_finset_dvd hown
    exact ne_of_mem_erase hj (inj (eq_of_dvd (prim i) (prim j) hij)).symm

/-- The irreducible factors of `∏_i (1 - X^{v_i})`, normalized at the origin. -/
theorem factorSet_denominator (prim : ∀ i, Primitive (v i)) :
    factorSet (denominator v) = Set.range fun i => binomial (v i) := by
  ext ϖ
  constructor
  · rintro ⟨irr, hdvd, one⟩
    have prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp irr
    have hdvd' : ϖ ∣ ∏ i, binomial (v i) := hdvd
    obtain ⟨i, -, hi⟩ := prime.exists_mem_finset_dvd hdvd'
    exact ⟨i, (eq_of_associated (irr.associated_of_dvd (irreducible_binomial (prim i)) hi) one
      (binomial_origin (prim i).ne_zero)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨irreducible_binomial (prim i),
      Finset.dvd_prod_of_mem (fun j => binomial (v j)) (mem_univ i),
      binomial_origin (prim i).ne_zero⟩

/-- The support of `1/(1 - X^w)`. -/
theorem ray_support (hs : PrimeSet S) {w : S →₀ ℕ} (hw : w ≠ 0) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (geo fun _ : Fin 1 => w) ≠ 0 ↔ ∃ n : ℕ, a = n • w := by
  refine (geo_support hs (m := 1) (e := fun _ => w) (fun _ => hw) a).trans ?_
  constructor
  · rintro ⟨n, hn⟩
    rw [Fin.sum_univ_one] at hn
    exact ⟨n 0, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨fun _ => n, by rw [Fin.sum_univ_one]; exact hn⟩

theorem raySum_support (hs : PrimeSet S) (hv : ∀ i, v i ≠ 0) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (raySum v) ≠ 0 ↔ ∃ (i : Fin κ) (n : ℕ), a = n • v i := by
  refine (coeff_sum_ne univ (F := fun i => geo fun _ : Fin 1 => v i)
    (fun i => geo_nat fun _ => hv i) a).trans ?_
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨n, hn⟩ := (ray_support hs (hv i) a).mp h
    exact ⟨i, n, hn⟩
  · rintro ⟨i, n, h⟩
    exact ⟨i, mem_univ i, (ray_support hs (hv i) a).mpr ⟨n, h⟩⟩

theorem raySum_limiting (hs : PrimeSet S) (θ : Option Label) (hv : ∀ i, v i ≠ 0) :
    limitingSupport (column θ fun _ : Unit => raySum v) =
      Set.range fun i => Fam.xvec S (index S (v i)) := by
  have h1 : listSupport (column θ fun _ : Unit => raySum v) = ⋃ i ∈ (univ : Finset (Fin κ)),
      listSupport (column θ fun _ : Unit => geo fun _ : Fin 1 => v i) := by
    ext s
    constructor
    · intro h
      rw [listSupport_column] at h
      obtain ⟨u, x, hx, e⟩ := h
      obtain ⟨i, n, hn⟩ := (raySum_support hs hv x).mp hx
      refine Set.mem_iUnion₂.mpr ⟨i, mem_univ i, ?_⟩
      rw [listSupport_column]
      exact ⟨u, x, (ray_support hs (hv i) x).mpr ⟨n, hn⟩, e⟩
    · intro h
      obtain ⟨i, -, h⟩ := Set.mem_iUnion₂.mp h
      rw [listSupport_column] at h ⊢
      obtain ⟨u, x, hx, e⟩ := h
      obtain ⟨n, hn⟩ := (ray_support hs (hv i) x).mp hx
      exact ⟨u, x, (raySum_support hs hv x).mpr ⟨i, n, hn⟩, e⟩
  have h2 : ∀ i, Fam.limSupport S (listSupport (column θ fun _ : Unit =>
      geo fun _ : Fin 1 => v i)) = {Fam.xvec S (index S (v i))} := fun i => by
    have h := geo_limiting hs θ (m := 1) (e := fun _ => v i) fun _ => hv i
    rw [Set.range_unique, convexHull_singleton, limitingSupport_eq] at h
    exact h
  rw [limitingSupport_eq, h1]
  refine (limSupport_biUnion univ fun i =>
    listSupport (column θ fun _ : Unit => geo fun _ : Fin 1 => v i)).trans ?_
  ext x
  constructor
  · intro h
    obtain ⟨i, -, h⟩ := Set.mem_iUnion₂.mp h
    rw [h2 i] at h
    exact ⟨i, (Set.mem_singleton_iff.mp h).symm⟩
  · rintro ⟨i, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨i, mem_univ i, ?_⟩
    rw [h2 i]
    exact Set.mem_singleton _

theorem points_injective (hs : PrimeSet S) (prim : ∀ i, Primitive (v i))
    (inj : Function.Injective v) : Function.Injective fun i => Fam.xvec S (index S (v i)) := by
  intro i j hij
  have h : dir (v i) = dir (v j) := by
    rw [dir_eq_index, dir_eq_index]
    exact hij
  obtain ⟨n, hn⟩ := multiple_of_dir hs (prim j) (prim i).ne_zero h
  exact inj (eq_of_multiple (prim i) hn)

/-- **The bound of Proposition 9.3 (a) is attained.** Let `v_1, …, v_κ` be distinct primitive vectors
with vanishing `p`-entry, and let `F = ∑_i 1/(1 - X^{v_i})`, at any seed.
* `F` is regular, and its support is the union of the rays `ℕ v_i`.
* `F` is the reduced fraction with denominator `Q = ∏_i (1 - X^{v_i})`, `Q(0) = 1`.
* The trace at `p` consists of the points `x(s(v_i))`, which are distinct; it has `κ` connected
  components.
* The restriction of `Q` to `X_p = 0` is `Q`. Its irreducible factors are the `1 - X^{v_i}`; there
  are `κ` of them.
Uses: none.
Difference: none. -/
theorem attained (hs : PrimeSet S) (θ : Option Label) (prim : ∀ i, Primitive (v i))
    (inj : Function.Injective v) {p : ℕ} (hp : p ∈ S) (hv : ∀ i, v i ⟨p, hp⟩ = 0) :
    RegularOperator S (raySum v) ∧
    (∀ a, MvPowerSeries.coeff a (raySum v) ≠ 0 ↔ ∃ (i : Fin κ) (n : ℕ), a = n • v i) ∧
    (((∏ i, (1 - monomial (v i) (1 : K)) : MvPolynomial S K) : RowRing S) * raySum v =
        (numerator v : RowRing S) ∧
      IsRelPrime (numerator v) (∏ i, (1 - monomial (v i) (1 : K))) ∧
      constantCoeff (∏ i, (1 - monomial (v i) (1 : K)) : MvPolynomial S K) = 1) ∧
    (trace (column θ fun _ : Unit => raySum v) p = Set.range (fun i => Fam.xvec S (index S (v i))) ∧
      Function.Injective (fun i => Fam.xvec S (index S (v i))) ∧
      Nat.card (ConnectedComponents (trace (column θ fun _ : Unit => raySum v) p)) = κ) ∧
    (restrictP ⟨p, hp⟩ (∏ i, (1 - monomial (v i) (1 : K))) = ∏ i, (1 - monomial (v i) (1 : K)) ∧
      factorSet (∏ i, (1 - monomial (v i) (1 : K))) =
        Set.range (fun i => (1 - monomial (v i) (1 : K) : MvPolynomial S K)) ∧
      (factorSet (restrictP ⟨p, hp⟩ (∏ i, (1 - monomial (v i) (1 : K))))).ncard = κ) := by
  have hv0 : ∀ i, v i ≠ 0 := fun i => (prim i).ne_zero
  have pinj := points_injective hs prim inj
  have htrace : trace (column θ fun _ : Unit => raySum v) p =
      Set.range (fun i => Fam.xvec S (index S (v i))) := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · have h := hx.1
      rwa [raySum_limiting hs θ hv0] at h
    refine ⟨by rw [raySum_limiting hs θ hv0]; exact hx, fun hp' => ?_⟩
    obtain ⟨i, rfl⟩ := hx
    show Fam.xvec S (index S (v i)) ⟨p, hp'⟩ = 0
    rw [← dir_eq_index, dir_apply hs, hv i, Nat.cast_zero, zero_mul, zero_div]
  have hrestrict : restrictP ⟨p, hp⟩ (denominator v) = denominator v := by
    have h : restrictP ⟨p, hp⟩ (denominator v) = ∏ i, restrictP ⟨p, hp⟩ (binomial (v i)) := by
      unfold restrictP denominator
      exact map_prod _ _ _
    rw [h]
    exact Finset.prod_congr rfl fun i _ => restrict_binomial (hv i)
  have hfactors := factorSet_denominator prim
  have hone : constantCoeff (denominator v) = 1 := by
    rw [denominator, map_prod]
    exact Finset.prod_eq_one fun i _ => binomial_origin (hv0 i)
  refine ⟨⟨numerator v, denominator v, hone, denominator_mul hv0⟩, raySum_support hs hv0,
    ⟨denominator_mul hv0, denominator_reduced prim inj, hone⟩, ⟨htrace, pinj, ?_⟩,
    hrestrict, hfactors, ?_⟩
  · have fin : (trace (column θ fun _ : Unit => raySum v) p).Finite := by
      rw [htrace]
      exact Set.finite_range _
    have td : TotallyDisconnectedSpace (trace (column θ fun _ : Unit => raySum v) p) :=
      totallyDisconnectedSpace_subtype_iff.mpr fin.countable.isTotallyDisconnected
    have bij : Function.Bijective (ConnectedComponents.mk :
        trace (column θ fun _ : Unit => raySum v) p → ConnectedComponents _) := by
      refine ⟨fun x y hxy => ?_, ConnectedComponents.surjective_coe⟩
      have h := ConnectedComponents.coe_eq_coe.mp hxy
      rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h
      exact Set.singleton_injective h
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), htrace,
      ← Nat.card_congr (Equiv.ofInjective _ pinj), Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hrestrict' : restrictP ⟨p, hp⟩ (∏ i, (1 - monomial (v i) (1 : K))) = denominator v :=
      hrestrict
    have binj : Function.Injective fun i => binomial (v i) := fun i j hij =>
      inj (eq_of_dvd (prim i) (prim j) (dvd_of_eq hij))
    rw [hrestrict', hfactors, ← Set.image_univ, Set.ncard_image_of_injective _ binj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

end Family

end
end CandidateI.Trace.Attained
