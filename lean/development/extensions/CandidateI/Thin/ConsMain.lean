import CandidateI.Thin.FinalMain
import CandidateI.Thin.ConsPowers
import CandidateI.Thin.ConsSteps
import CandidateI.Thin.ConsLifts

/-!
# Consequences of Theorem `thin`, unconditional forms

The corollaries of `ConsPowers`, `ConsSteps` and `ConsLifts` with the argument `Theorem92AC`
discharged by `CandidateI.Thin.Final.thin_ac_proved`. Assertion (b) of Theorem `thin` is
available only from Lemma `ev` (`thin_of_ev`), so the form of Corollary `steps` with (b) keeps
that hypothesis.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open BetaI MvPolynomial CandidateI.Powers
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet}

/-- **Corollary `firstpowers`, case of Theorem `thin`.** -/
theorem firstpowers_thin_case {Λ : Labels} (hs : PrimeSet S) (B : Λ → RowRing S)
    (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    {p : ℕ} (hp : p.Prime) (fin : (trace (fun _ : Unit => B) p).Finite)
    {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PowerBasis.degreeAt φ (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) =
        ((N - N / index S a : ℕ) : Cardinal) ∧
      (letI := φ.toAlgebra
      AlgebraicIndependent K
          (fun n : ↥(FirstPowers.kept N (index S a)) => powVal φ α (action hs B) n.val) ∧
        IsTranscendenceBasis K (fun n : ↥(FirstPowers.kept N (index S a)) =>
          (⟨powVal φ α (action hs B) n.val, IntermediateField.subset_adjoin K _
            ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
            IntermediateField.adjoin K
              (Set.range fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val)))) ∧
      (letI := φ.toAlgebra
      ∃ k : ℕ → K,
        RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α (action hs B) n.val) :
            MvPolynomial ↥(Icc 1 N) K →ₐ[K] I4Descenso.evaluationField v).toRingHom =
          Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)}) :=
  firstpowers_of_thin thin_ac_proved hs B den num eq red P lcm unit a ha pa N sub hp fin v φ nz lt

/-- **Corollary `steps`, (a) and (c).** -/
theorem steps {L : Labels} {I : Type} [Fintype I] (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : I → I4Descenso.evaluationField v) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    PartA φ A α y ∧ PartC φ A α y :=
  steps_of_thin thin_ac_proved hs A reg b hb hp c hc F hF hA E v φ α nz lt y hy

/-- **Corollary `steps`, (a), (b) and (c)**, with Lemma `ev` (used only for (b)). -/
theorem steps_of_ev (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S)
    {L : Labels} {I : Type} [Fintype I] (hs : PrimeSet S)
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {p : ℕ} (hp : p ∈ S)
    (c : ℕ) (hc : ∀ i, ¬ p ∣ b i → ∃ e, b i = c ^ e) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : I → I4Descenso.evaluationField v) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y :=
  steps_of_thin_all (thin_of_ev hev) hs A reg b hb hp c hc F hF hA E v φ α nz lt y hy

/-- **Every finite sublist specializes (case of Theorem `thin`).** -/
theorem sublistsSpecialize_thin_case {L : Labels} (hs : PrimeSet S) {I : Type}
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) {α : K} (hx : InDisc α) :
    CandidateI.Lifts.SublistsSpecialize (fun i => action hs (A i)) α :=
  sublistsSpecialize_of_thin thin_ac_proved hs A reg hp fin hx

/-- **Corollary `liftdegree`, case of Theorem `thin`.** -/
theorem liftdegree_thin_case {L : Labels} (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) :
    ∃ (J : Type) (fin : Fintype J)
      (B : @I4Base.Disc.Presentation K _ embed rational I (fun i => action hs (A i)) J fin),
      ∀ a (ha : InDisc a), B.LiftsAt a ha :=
  liftdegree_of_thin thin_ac_proved hs A reg hp fin

/-- **Corollary `homlift`, case of Theorem `thin`.** -/
theorem homlift_thin_case {L : Labels} (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) (a : K) (ha : InDisc a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : MvPolynomial.eval₂Hom embed (fun j => j.elim 1
      (fun i => I4Base.Disc.value embed (action hs (A i)) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) (Polynomial K), Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      MvPolynomial.eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom
        (fun j => j.elim 1 fun i => action hs (A i)) Q = 0 :=
  homlift_of_thin thin_ac_proved hs A reg hp fin a ha P d hom rel

end
end CandidateI.Thin.Cons
