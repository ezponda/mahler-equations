import CandidateI.Printed.FirstPowersFunctions
import CandidateI.Directions
import CandidateI.Thin.TraceChoice

/-!
# Enlarging `S` in Corollary 16.2 (`firstpowers`)

Article I, Section 16, first step of the proof of Corollary 16.2 (`grids.tex`, lines 88 to 89): "Enlarge `S`
by the primes up to `N`. This changes neither `B` nor `Δ`."

For `S ⊆ T` the entries of `B` are read over `T` by `widenSymbol`, and polynomials by `widen`. This file
shows that all data of the corollary pass to `T`: reduced fractions (`widen_clear`, `widen_coprime`), the
least common multiple (`widen_lcm`), the exponents and their dilations (`index_widen`, `sum_widen`), the
dimension of the support (`dim_widen`), the function (`action_widen`) and the trace at a prime
(`trace_widenList`); and that the conclusion over `T` is the conclusion over `S` (`values_of_larger`,
`functions_of_larger`). No external input.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open I4Descenso.PrintedRotation (widenSymbol widenSymbol_regular)
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S T : Alphabet} (incl : S ⊆ T) {Λ : Labels}

/-! ### Divisibility -/

/-- The variables of `T`, split into the ones outside `S` and the ones of `S`. -/
def splitVars : T ≃ {x : T // x.val ∉ S} ⊕ S where
  toFun x := if h : x.val ∈ S then Sum.inr ⟨x.val, h⟩ else Sum.inl ⟨x, h⟩
  invFun := Sum.elim Subtype.val (includePrime incl)
  left_inv x := by
    by_cases h : x.val ∈ S
    · simp only [h, dite_true, Sum.elim_inr, includePrime]
    · simp only [h, dite_false, Sum.elim_inl]
  right_inv y := by
    rcases y with ⟨x, h⟩ | p
    · exact dite_eq_right h
    · exact dite_eq_left (show (includePrime incl p).val ∈ S from p.2)

theorem splitVars_include (p : S) : splitVars incl (includePrime incl p) = Sum.inr p :=
  (splitVars incl).right_inv (Sum.inr p)

/-- `K[X_p : p ∈ T]` as a polynomial ring over `K[X_p : p ∈ S]`. -/
theorem exists_constants : ∃ Φ : MvPolynomial T K ≃ₐ[K]
    MvPolynomial {x : T // x.val ∉ S} (MvPolynomial S K), ∀ q, Φ (widen incl q) = C q := by
  refine ⟨(renameEquiv K (splitVars incl)).trans (sumAlgEquiv K _ _), fun q => ?_⟩
  rw [AlgEquiv.trans_apply, renameEquiv_apply, widen, rename_rename]
  induction q using MvPolynomial.induction_on with
  | C a => rw [rename_C, sumAlgEquiv_C_inl]
  | add p q hp hq => rw [map_add, map_add, hp, hq, C_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, rename_X, Function.comp_apply, splitVars_include, sumAlgEquiv_X_inr, C_mul]

theorem widen_dvd_iff {Φ : MvPolynomial T K ≃ₐ[K] MvPolynomial {x : T // x.val ∉ S} (MvPolynomial S K)}
    (hΦ : ∀ q, Φ (widen incl q) = C q) (x : MvPolynomial S K) (q : MvPolynomial T K) :
    widen incl x ∣ q ↔ ∀ m, x ∣ (Φ q).coeff m := by
  rw [← C_dvd_iff_dvd_coeff, ← hΦ]
  exact (map_dvd_iff Φ).symm

/-- The least common multiple does not change. -/
theorem widen_lcm {den : Λ → MvPolynomial S K} {P : MvPolynomial S K}
    (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ P ∣ C) (Q : MvPolynomial T K) :
    (∀ j, widen incl (den j) ∣ Q) ↔ widen incl P ∣ Q := by
  obtain ⟨Φ, hΦ⟩ := exists_constants incl
  rw [widen_dvd_iff incl hΦ]
  constructor
  · exact fun h m => (lcm _).mp fun j => (widen_dvd_iff incl hΦ _ _).mp (h j) m
  · exact fun h j => (widen_dvd_iff incl hΦ _ _).mpr fun m => (lcm _).mpr (h m) j

/-- Fractions in lowest terms stay in lowest terms. -/
theorem widen_coprime {x y : MvPolynomial S K} (hx : x ≠ 0) (h : IsRelPrime x y) :
    IsRelPrime (widen incl x) (widen incl y) := by
  obtain ⟨Φ, hΦ⟩ := exists_constants incl
  intro d h1 h2
  have h1' := map_dvd Φ h1
  rw [hΦ] at h1'
  obtain ⟨b, hb, e⟩ := (dvd_C_iff_exists hx).mp h1'
  have h2' := map_dvd Φ h2
  rw [hΦ, e, C_dvd_iff_dvd_coeff] at h2'
  have hb' : b ∣ y := by simpa only [coeff_zero_C] using h2' 0
  have u : IsUnit (Φ d) := by
    rw [e]
    exact (h hb hb').map C
  exact (MulEquiv.isUnit_map Φ).mp u

theorem widen_clear {P num : MvPolynomial S K} {b : RowRing S} (eq : (P : RowRing S) * b = num) :
    (widen incl P : RowRing T) * widenSymbol incl b = widen incl num := by
  simp only [widenSymbol, widen]
  rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← map_mul, eq]

theorem widen_unit {P : MvPolynomial S K} (unit : constantCoeff P = 1) :
    constantCoeff (widen incl P) = 1 := by
  rwa [widen, constantCoeff_rename]

/-! ### Exponents -/

/-- An exponent over `S` read over `T`. -/
def lift (e : Expn S) : Expn T := Finsupp.mapDomain (includePrime incl) e

theorem lift_injective : Function.Injective (lift incl) :=
  Finsupp.mapDomain_injective (A1.includePrime_injective incl)

theorem index_widen (e : Expn S) : index T (lift incl e) = index S e :=
  (congrArg (index T) (Finsupp.embDomain_eq_mapDomain (Thin.Fam.incl incl) e).symm).trans
    (Thin.Final.index_embDomain incl e)

theorem support_widen (P : MvPolynomial S K) :
    (widen incl P).support = P.support.image (lift incl) :=
  support_rename_of_injective (A1.includePrime_injective incl)

theorem coeff_widen (P : MvPolynomial S K) (e : Expn S) :
    (widen incl P).coeff (lift incl e) = P.coeff e :=
  coeff_rename_mapDomain _ (A1.includePrime_injective incl) P e

theorem lift_mem {P : MvPolynomial S K} {a : Expn S} (ha : a ∈ P.support) :
    lift incl a ∈ (widen incl P).support := by
  rw [support_widen]
  exact Finset.mem_image_of_mem _ ha

theorem lift_max {P : MvPolynomial S K} {a : Expn S} (pa : ∀ i ∈ P.support, index S i ≤ index S a) :
    ∀ i ∈ (widen incl P).support, index T i ≤ index T (lift incl a) := by
  intro i hi
  rw [support_widen] at hi
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
  rw [index_widen, index_widen]
  exact pa e he

theorem sum_widen {M : Type} [AddCommMonoid M] (P : MvPolynomial S K) (f : ℕ → K → M) :
    ∑ e ∈ (widen incl P).support, f (index T e) ((widen incl P).coeff e) =
      ∑ e ∈ P.support, f (index S e) (P.coeff e) := by
  rw [support_widen, Finset.sum_image fun x _ y _ h => lift_injective incl h]
  exact Finset.sum_congr rfl fun e _ => by rw [index_widen, coeff_widen]

theorem rowCoeff_widen (P : MvPolynomial S K) (N m : ℕ) :
    rowCoeff (widen incl P) N m = rowCoeff P N m :=
  funext fun n => sum_widen incl P fun i c => if m * i = n.val then c else 0

/-- The dimension of the support does not increase. -/
theorem dim_widen (P : MvPolynomial S K) :
    Bridge.dim (widen incl P).support ≤ Bridge.dim P.support := by
  let E := Function.ExtendByZero.linearMap ℚ (includePrime incl)
  have le : Submodule.span ℚ (Bridge.vec '' ((widen incl P).support : Set (Expn T))) ≤
      (Submodule.span ℚ (Bridge.vec '' (P.support : Set (Expn S)))).map E := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, support_widen] at hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have h : Bridge.vec (lift incl e) = E (Bridge.vec e) :=
      Width.vec_mapDomain (A1.includePrime_injective incl) e
    rw [h]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨e, he, rfl⟩)
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le E _)

/-! ### Functions and traces -/

/-- The function `F_B` does not change. -/
theorem action_widen (hs : PrimeSet S) (ht : PrimeSet T) {B : Λ → RowRing S}
    (reg : ∀ j, RegularOperator S (B j)) :
    action ht (fun j => widenSymbol incl (B j)) = action hs B :=
  Thin.Final.widen_action incl hs ht (A := fun _ : Unit => B) (fun _ => reg) ()

/-- Finiteness of the trace at `p` is preserved. -/
theorem trace_widenList (hs : PrimeSet S) {I : Type} (A : I → Λ → RowRing S) {p : ℕ}
    (fin : (Thin.Final.trace A p).Finite) :
    (Thin.Final.trace (fun i j => widenSymbol incl (A i j)) p).Finite := by
  have e : Thin.Final.trace (Thin.Final.widenList incl A) p =
      Thin.Fam.limSupport T (Thin.Final.listSupport A) ∩ {y : ↥T → ℝ | ∀ h : p ∈ T, y ⟨p, h⟩ = 0} := by
    ext y
    change (y ∈ Thin.Final.limitingSupport (Thin.Final.widenList incl A) ∧ _) ↔ _
    rw [Thin.Final.limitingSupport_eq, Thin.Final.widen_support]
    rfl
  change (Thin.Final.trace (Thin.Final.widenList incl A) p).Finite
  rw [e, Thin.Choice.trace_widen hs incl A p]
  exact fin.image _

/-! ### The conclusions -/

/-- The conclusion for values over `T` is the conclusion over `S`. -/
theorem values_of_larger {F : Type} [NormedField F] (hs : PrimeSet S) (ht : PrimeSet T) (φ : K →+* F)
    {α : K} {g : Series} (g0 : PowerSeries.constantCoeff g = 0) (P : MvPolynomial S K) (a : Expn S)
    {N : ℕ} (h : ValueConclusion φ α g (widen incl P) (index T (lift incl a)) N) :
    ValueConclusion φ α g P (index S a) N := by
  rw [index_widen] at h
  obtain ⟨deg, ai, basis, k, hk, ker⟩ := h
  refine ⟨deg, ai, basis, k, fun m hm => ?_, ker.trans ?_⟩
  · obtain ⟨h1, h2⟩ := hk m hm
    rw [widenAction hs ht incl P g0] at h1
    exact ⟨h1, (sum_widen incl P fun i c => φ c * powVal φ α g (m * i)).symm.trans h2⟩
  · have e (m : ℕ) (r : K) : row (widen incl P) N m r = row P N m r := by
      rw [CandidateI.Powers.row, CandidateI.Powers.row, rowCoeff_widen]
    simp only [e]

/-- The conclusion for elements of a field over `T` is the conclusion over `S`. -/
theorem conclusion_widen {F E : Type} [Field F] [Field E] [Algebra F E] (cm : K →+* F)
    (P : MvPolynomial S K) {D N : ℕ} {y z : ℕ → E} (h : Conclusion cm (widen incl P) D N y z) :
    Conclusion cm P D N y z := by
  obtain ⟨deg, ai, basis, r, hr, ker⟩ := h
  refine ⟨deg, ai, basis, r, hr, ker.trans ?_⟩
  have e (m : ℕ) (r : F) : rowOver cm (widen incl P) N m r = rowOver cm P N m r := by
    rw [rowOver, rowOver, rowCoeff_widen]
  simp only [e]

/-- The conclusion for functions over `T` is the conclusion over `S`. -/
theorem functions_of_larger (hs : PrimeSet S) (ht : PrimeSet T) {g : Series}
    (g0 : PowerSeries.constantCoeff g = 0) (P : MvPolynomial S K) (a : Expn S) {N : ℕ} (k : Type)
    [Field k] [Algebra K k]
    (h : FunctionConclusion g (widen incl P) (index T (lift incl a)) N k) :
    FunctionConclusion g P (index S a) N k := by
  rw [index_widen] at h
  unfold FunctionConclusion at h ⊢
  rw [widenAction hs ht incl P g0] at h
  let _ : Algebra (Functional.Rat k) (LaurentSeries k) := CoeffExtension.rationalLaurent.toAlgebra
  exact conclusion_widen (F := Functional.Rat k) (E := LaurentSeries k) incl _ P h

/-! ### The alphabet of the proof -/

/-- `S` with the primes up to `N`. -/
def larger (S : Alphabet) (N : ℕ) : Alphabet := S ∪ (Icc 1 N).biUnion Nat.primeFactors

theorem larger_prime (hs : PrimeSet S) (N : ℕ) : PrimeSet (larger S N) := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact hs p h
  · obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors hn

theorem subset_larger (S : Alphabet) (N : ℕ) : S ⊆ larger S N := Finset.subset_union_left

theorem primes_larger (S : Alphabet) (N : ℕ) : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ larger S N :=
  fun _ hn => (Finset.subset_biUnion_of_mem Nat.primeFactors hn).trans Finset.subset_union_right

end CandidateI.Printed.FirstPowers
