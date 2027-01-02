import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.FacePrinted
import ArticleOne.Run102

/-!
# Theorem 6.3 (`paircones`) with the printed hypothesis

`I4Contacto.Run102.pairconesComplex` starts from the interface `ArticleI.Manuscript.Family`
(common denominator, numerators, series), its `operatorSupport`, and `Effective.LimitCover`
(limits along sequences of exponent vectors). Here the hypothesis is the printed one:

* the series are `f i = F_{B i}` for symbols `B i` (as in `CandidateI.FacePrinted`), the seeds
  having conductors supported on `S` (the standing convention of Section 2);
* the support is `CandidateI.FacePrinted.PrintedSupport B` (the `s(a)` with `[X^a]B_{i,Θ} ≠ 0`);
* `x(s) = (ν_p(s) log p / log s)_{p ∈ S}`, and every limit of `x(s)` as `s → ∞` through the
  support (a cluster point of `x` along `atTop ⊓ 𝓟 support`, as `CandidateI.Thin.Fam.limSupport`)
  lies in one of finitely many regions `x ≥ b_i`, `b_i ≥ 0`, `‖b_i‖₁ ≤ 1`,
  `Σ_i (1 − ‖b_i‖₁) < 1`.

Bridge 1 (`operatorSupport_iff`): the family built from a common denominator has
`operatorSupport = PrintedSupport` (the denominator is a unit of the power series ring).
Bridge 2 (`limitCover_of_printed`): along exponent vectors `direction a = x(s(a))`
(`direction_eq`), and a convergent sequence of directions with `s(a_n) → ∞` gives a cluster point.

The conclusion is that of the stable theorem (`Specializes`: convergence, values, rank and ideal
in the given complex embedding). The intermediate assertion "(shifts) holds with `H = exp M`" of
the printed statement is not part of it (as in the stable row).
-/

noncomputable section

namespace CandidateI.PairconesPrinted

open ArticleI ArticleI.Manuscript I4Contacto Real Filter Topology
open scoped Classical

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series}

/-- `x(s) = (ν_p(s) log p / log s)_{p ∈ S}`. -/
def xvec (S : Alphabet) (s : ℕ) : S → ℝ :=
  fun p => (s.factorization p : ℝ) * log ((p : ℕ) : ℝ) / log (s : ℝ)

/-- `x` is a limit of `x(s)` as `s → ∞` through the dilations allowed by `allow`. -/
def PrintedLimit (allow : ℕ → Prop) (x : S → ℝ) : Prop :=
  MapClusterPt x (atTop ⊓ 𝓟 {s | allow s}) (xvec S)

theorem direction_eq (hs : PrimeSet S) (a : Expn S) :
    Effective.direction a = xvec S (index S a) := by
  funext p
  simp only [Effective.direction, xvec, indexFactor hs]

/-- Bridge 2: the printed condition on limits gives `Effective.LimitCover`. -/
theorem limitCover_of_printed (hs : PrimeSet S) {allow : ℕ → Prop} {ι : Type} {b : ι → S → ℝ}
    (h : ∀ x, PrintedLimit allow x → ∃ i, ∀ p, b i p ≤ x p) : Effective.LimitCover allow b := by
  intro a ha ht x hx
  apply h x
  have h1 : Tendsto (fun n => index S (a n)) atTop (atTop ⊓ 𝓟 {s | allow s}) :=
    tendsto_inf.mpr ⟨ht, tendsto_principal.mpr (Eventually.of_forall ha)⟩
  have h2 : Tendsto (xvec S ∘ fun n => index S (a n)) atTop (𝓝 x) := by
    have e : (xvec S ∘ fun n => index S (a n)) = fun n => Effective.direction (a n) := by
      funext n
      exact (direction_eq hs (a n)).symm
    rw [e]
    exact hx
  exact MapClusterPt.of_comp h1 h2.mapClusterPt

/-- The interface `Family` determined by symbols `B i` of the `f i` and a common denominator. -/
def family (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S) (D : MvPolynomial S K)
    (N : I → L → MvPolynomial S K) (one : MvPolynomial.constantCoeff D = 1)
    (hDN : ∀ i j, (D : RowRing S) * B i j = N i j)
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S) : Family S I where
  primes := hs
  labels := L
  D := D
  unit := one
  numerator := N
  series := f
  normalized := fun i => by rw [sym i]; exact I4Base.Operators.action_zero hs (B i)
  equation := fun i => by
    rw [sym i]; exact I4Base.Operators.action_clear hs (B i) D (N i) (hDN i)
  conductor := cnd

omit [Fintype I] in
/-- Bridge 1: the operator support of that family is the printed support of the symbols. -/
theorem operatorSupport_iff (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (D : MvPolynomial S K) (N : I → L → MvPolynomial S K) (one : MvPolynomial.constantCoeff D = 1)
    (hDN : ∀ i j, (D : RowRing S) * B i j = N i j)
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S) (t : ℕ) :
    operatorSupport (family hs B D N one hDN sym cnd) t ↔ FacePrinted.PrintedSupport B t := by
  constructor
  · rintro ⟨i, l, B', m, hB', hc, ht⟩
    change B' * (D : RowRing S) = (N i l : RowRing S) at hB'
    have hu : IsUnit (D : RowRing S) :=
      Effective.regular (FacePrinted.data hs (B i) D (N i) one (hDN i) (sym i))
    have e : B' = B i l := by
      apply hu.mul_right_cancel
      rw [hB', mul_comm (B i l)]
      exact (hDN i l).symm
    exact ⟨i, l, m, ht, e ▸ hc⟩
  · rintro ⟨i, l, m, ht, hc⟩
    exact ⟨i, l, B i l, m, by rw [mul_comm]; exact hDN i l, hc, ht⟩

/-- **Theorem 6.3 (`paircones`), printed hypothesis.** The series of the list are `f i = F_{B i}`
for symbols `B i` (entries regular at the origin, seeds with conductors supported on `S`);
`b_i ≥ 0`, `‖b_i‖₁ ≤ 1`, `Σ_i (1 − ‖b_i‖₁) < 1`, and every limit of `x(s)` as `s → ∞` through
the support lies in one of the regions `x ≥ b_i`. Then at every algebraic `0 < |α| < 1` in the
given complex embedding the values converge, the transcendence degree is the class rank and the
relation ideal is generated as in (ideal) (`Specializes f α`; class rank as in
`CandidateI.FacePrinted.classRank_symbols`). The hypothesis `cnd` (seeds with conductors supported
on `S`) is the printed convention of Section 2, required by the interface `Family`. The sentence
on (shifts) is `CandidateI.ShiftsPrinted.shifts_printed`. -/
theorem paircones_printed [ExternalInput.Evertse] (hs : PrimeSet S) {α : K} (hx : InDisc α)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PrintedLimit (FacePrinted.PrintedSupport B) x → ∃ i, ∀ p, b i p ≤ x p) :
    Specializes f α := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (family hs B D N one hDN sym cnd) = FacePrinted.PrintedSupport B :=
    funext fun t => propext (operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : Effective.LimitCover (operatorSupport (family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact limitCover_of_printed hs cov
  exact I4Contacto.Run102.pairconesComplex (family hs B D N one hDN sym cnd) pb le strict cov' hx

/-- **Theorem 8.1 (`localbound`) under the strict cover of Theorem 6.3, printed hypothesis.**
Same hypotheses as `paircones_printed`; at every place `v` of a number field `E` with an embedding
`φ` of `K` into the completion and `0 < |α|_v < 1`: rank and affine ideal at `v` and, for fixed
`u`, `|R(y)|_v ≥ exp(−C h)` for `R ∈ ℤ[Y]` of degree `≤ u` outside the specialized ideal and `h`
large (`Effective.StrictLocalBound`, the conclusion of `Effective.strictLocalAtPlace`), with the
values: every series converges absolutely at `φ α` with sum `values51 φ α f i`
(`I4Contacto.Absolute`, as `CandidateI.Places.atPlaceValues`). The hypothesis `cnd` (seeds with
conductors supported on `S`) is the printed convention of Section 2. -/
theorem strictLocal_printed [ExternalInput.Evertse] {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    {L : Labels} (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PrintedLimit (FacePrinted.PrintedSupport B) x → ∃ i, ∀ p, b i p ≤ x p)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧ Effective.StrictLocalBound φ f α := by
  have sol := FacePrinted.solutions_of_symbols hs B reg sym
  refine ⟨fun i => ⟨hasValues51 hs sol φ lt i,
    I4Descenso.Specialization.converges φ (sol i) (φ α) lt⟩, ?_⟩
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (family hs B D N one hDN sym cnd) = FacePrinted.PrintedSupport B :=
    funext fun t => propext (operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : Effective.LimitCover (operatorSupport (family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact limitCover_of_printed hs cov
  exact Effective.strictLocalAtPlace (family hs B D N one hDN sym cnd) pb le strict cov' v φ nz lt

end CandidateI.PairconesPrinted
