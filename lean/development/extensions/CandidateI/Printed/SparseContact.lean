import ArticleOne.I4DispersaPrintedRatioBasis
import ArticleOne.I4DispersaLogInput
import ArticleOne.Endpoints

/-!
# Lemma 14.3 (`sp:contact`): contact for sections of a sparse series

Article I, Section 14 (`sparse.tex`, lines 268 to 275). The development keeps the auxiliary prime,
the residue field and the reduced minor in the statement (`I4Dispersa.ContactFor`). Here the lemma is
stated for the truncated section columns `g` alone, and for a polynomial `P(z, Y)`.

Notation, for a height `H`: `m = s.m H` is the modulus of Lemma 14.2 (`I4Dispersa.Scheme`),
`U = log H - m^{1/10}` is `lowerCut H m`, `L = log H + m^{1/2 - δ/2}` is `upperCut H m δ` and
`N = ⌊exp L⌋`. A `SectionBasis` is the choice of actual section columns `C_1, …, C_R` with a
nonsingular minor in the rows (sp:rows), and `sectionSeries` is
`g_j(z) = ∑_{log s(a) ≥ U} [X^a] C_j z^{s(a)}`.
-/

set_option autoImplicit false

open ArticleI I4Dispersa I4Base.Moduli I4Base.Norm I4Base.Reduction Finset Filter
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet} {E ι : Type} [Field E] [NumberField E] [Fintype ι]
  {B : ι → MvPowerSeries S E}

/-- The truncated section columns `g_j(z) = ∑_{log s(a) ≥ U} [X^a] C_j z^{s(a)}`, read in `ℂ`. -/
def sectionSeries {m d : ℕ} (C : SectionBasis B m d) (U : ℝ) (τ : E →+* ℂ) :
    Fin C.R → PowerSeries ℂ :=
  genuine (sections m C.res (B ∘ C.src)) U τ

/-- `P(z, g(z))` for `P ∈ ℂ[z][Y]`. -/
def substitute {R : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℂ)) (g : Fin R → PowerSeries ℂ) :
    PowerSeries ℂ :=
  P.eval₂ Polynomial.coeToPowerSeries.ringHom g

/-- A polynomial in `z` and `Y` as an auxiliary series, listing its monomials. -/
theorem substitute_eq {R H : ℕ} (P : MvPolynomial (Fin R) (Polynomial ℂ))
    (g : Fin R → PowerSeries ℂ) (deg : ∀ e, (P.coeff e).natDegree ≤ H) :
    substitute P g = auxiliary g (fun j : ↥(P.support ×ˢ range (H + 1)) => j.val.2)
      (fun j => j.val.1) (fun j => (P.coeff j.val.1).coeff j.val.2) := by
  let f : (Fin R →₀ ℕ) × ℕ → PowerSeries ℂ := fun j =>
    (P.coeff j.1).coeff j.2 • ((∏ a ∈ j.1.support, g a ^ j.1 a) * PowerSeries.X ^ j.2)
  change _ = ∑ j : ↥(P.support ×ˢ range (H + 1)), f j.val
  rw [Finset.sum_coe_sort (P.support ×ˢ range (H + 1)) f, Finset.sum_product, substitute,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  have p := (P.coeff e).as_sum_range' (H + 1) (Nat.lt_succ_of_le (deg e))
  conv_lhs => rw [p]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((Polynomial.monomial t ((P.coeff e).coeff t) : Polynomial ℂ) : PowerSeries ℂ) * _ = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_X]
  simp only [f, PowerSeries.smul_eq_C_mul]
  ring

/-- Lemma 14.3, with the lower bound (b) for linear forms in logarithms as an argument. -/
theorem sparse_contactOfRealQ (mat : I4ExternalInputs.MatveevRealQ) (hS : PrimeSet S) {p₀ : ℕ}
    (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) :
    ∃ (δ₀ : ℝ) (D₀ : ℕ), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ s : Scheme S p₀,
      ∀ d : ℕ → ℕ, Subpower s.m d → ∀ᶠ H in atTop,
        ∃ C : SectionBasis B (s.m H) D₀, ∀ τ : E →+* ℂ,
          ∀ P : MvPolynomial (Fin C.R) (Polynomial ℂ), P ≠ 0 →
            (∀ e, (P.coeff e).natDegree ≤ H) → P.totalDegree ≤ d H →
            (substitute P (sectionSeries C (lowerCut H (s.m H)) τ)).order ≤
              ((⌊Real.exp (upperCut H (s.m H) δ)⌋₊ / 2 : ℕ) : ℕ∞) := by
  obtain ⟨w⟩ := model D hD B clear
  obtain ⟨A, X, ha, logs⟩ := logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ mat) hS
  let c := ⌈2 * A⌉₊
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : S => Real.log (primes S i)).bddAbove
  refine ⟨1 / 5 / ((c : ℝ) + 2), w.d, by positivity, ?_⟩
  intro δ pδ small s d sub
  have fit : δ * ((c : ℝ) + 2) ≤ 1 / 5 := (le_div_iff₀ (by positivity)).mp small
  obtain ⟨p, -, ev, -⟩ := w.contactAndPrintedRatioOnScheme s hS logs ha (Nat.le_ceil _)
    (le_max_left 0 M) (fun i => (hM ⟨i, rfl⟩).trans (le_max_right _ M)) pδ fit ind d sub
  filter_upwards [ev] with H h
  obtain ⟨-, -, -, C, contact, -⟩ := h
  refine ⟨C, fun τ P nz zdeg ydeg => ?_⟩
  obtain ⟨i, hi, ne⟩ := contact τ (fun j : ↥(P.support ×ˢ range (H + 1)) => j.val.2)
    (fun j => j.val.1)
    (fun j k e => Subtype.ext (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)))
    (fun j => ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp j.property).2),
      (MvPolynomial.le_totalDegree (Finset.mem_product.mp j.property).1).trans ydeg⟩)
    (fun j => (P.coeff j.val.1).coeff j.val.2)
    (by
      intro zero
      obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.mp nz
      apply he
      ext t
      by_cases ht : t ≤ H
      · exact congrFun zero ⟨(e, t), Finset.mem_product.mpr
          ⟨MvPolynomial.mem_support_iff.mpr he, Finset.mem_range.mpr (Nat.lt_succ_of_le ht)⟩⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((zdeg e).trans_lt (not_le.mp ht)))
  have eq := substitute_eq P (sectionSeries C (lowerCut H (s.m H)) τ) zdeg
  refine (PowerSeries.order_le i ?_).trans (by exact_mod_cast hi)
  rw [eq]
  exact ne

/-- **Lemma 14.3 (`sp:contact`).** Let `B_1, …, B_t` be symbols over a number field `E` with a common
presentation `B_i = N_i / D`, `D(0) = 1`, and independent classes modulo polynomials. Let `δ > 0` be
small in terms of `S`, let `m = m(H)` be the moduli of Lemma 14.2 and let `d = m^{o(1)}`. For all
sufficiently large `H`, with the chosen section columns, every nonzero `P ∈ ℂ[z, Y_1, …, Y_R]` with
`deg_z P ≤ H` and total `Y`-degree at most `d` satisfies `ord_0 P(z, g(z)) ≤ N/2`.
Uses: (b), through the gap (sp:gap). -/
theorem sparse_contact (hS : PrimeSet S) {p₀ : ℕ}
    (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) :
    ∃ (δ₀ : ℝ) (D₀ : ℕ), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ s : Scheme S p₀,
      ∀ d : ℕ → ℕ, Subpower s.m d → ∀ᶠ H in atTop,
        ∃ C : SectionBasis B (s.m H) D₀, ∀ τ : E →+* ℂ,
          ∀ P : MvPolynomial (Fin C.R) (Polynomial ℂ), P ≠ 0 →
            (∀ e, (P.coeff e).natDegree ≤ H) → P.totalDegree ≤ d H →
            (substitute P (sectionSeries C (lowerCut H (s.m H)) τ)).order ≤
              ((⌊Real.exp (upperCut H (s.m H) δ)⌋₊ / 2 : ℕ) : ℕ∞) :=
  sparse_contactOfRealQ Port103.realQ hS D hD clear ind

end CandidateI.Printed
