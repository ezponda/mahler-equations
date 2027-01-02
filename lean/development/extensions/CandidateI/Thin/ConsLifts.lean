import CandidateI.Thin.ConsBase
import CandidateI.Lifts

/-!
# Corollaries `liftdegree` and `homlift` (Corollaries 2.5, 2.6), case of Theorem `thin`

Article I, `papers/I/operators.tex`, Corollaries `liftdegree` and `homlift`, under the hypothesis of
Theorem `thin` (finite trace at a prime). The premise `SublistsSpecialize` of
`CandidateI.Lifts.liftdegree_of_sublists` and `homlift_of_sublists` (every finite sublist of the
family specializes at `α` in the given complex embedding) is derived here from `Theorem92AC`:

* a sublist `A ∘ b` has support inside that of `A`, so its trace at `p` is contained in that of
  `A` (`trace_comp`);
* the given complex embedding is an embedding into the evaluation field `ℂ` of an archimedean
  place of `ℚ` (`placeQ`, `embedQ`), where Theorem `thin` applies;
* assertion (a) at that place is the statement `Specializes` (`specializes_of_thin`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet} {L : Labels}

/-- An archimedean place of `ℚ`; its evaluation field is `ℂ`. -/
def placeQ : I4Descenso.Place ℚ := Sum.inl (NumberField.InfinitePlace.mk (algebraMap ℚ ℂ))

/-- The given complex embedding `K ⊂ ℂ`, into the evaluation field of `placeQ`. -/
def embedQ : K →+* I4Descenso.evaluationField placeQ := embed

/-- A sublist has trace inside the trace of the list. -/
theorem trace_comp {I J : Type} (A : I → L → RowRing S) (b : J → I) (p : ℕ) :
    trace (A ∘ b) p ⊆ trace A p := by
  refine trace_mono p ?_
  rw [limitingSupport_eq, limitingSupport_eq]
  refine Fam.limSupport_mono S ?_
  rintro n ⟨j, l, a, h, rfl⟩
  exact ⟨b j, l, a, h, rfl⟩

/-- **Theorem `thin`, (a), in the given complex embedding**, in the form `Specializes`
(convergence, values, rank and ideal). -/
theorem specializes_of_thin (thin : Theorem92AC) (hs : PrimeSet S) {J : Type} [Fintype J]
    (A : J → L → RowRing S) (reg : ∀ j l, RegularOperator S (A j l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) {α : K} (hx : InDisc α) :
    Specializes (fun j => action hs (A j)) α := by
  have lt : ‖embedQ α‖ < 1 := hx.2
  have hy := values_exist hs A reg embedQ lt
  obtain ⟨hA, -⟩ := thin S hs L J A reg p hp fin ℚ placeQ embedQ α hx.1 lt _ hy
  have hR := rankAndIdeal_of_partA hs A reg embedQ α _ hA
  refine ⟨fun j => converges (solutions hs A reg j), values51 embedQ α
    (fun j => action hs (A j)), fun j => (hy j).1, hR.1, hR.2⟩

/-- **The premise `SublistsSpecialize`, from Theorem `thin`**, for the functions `F_{A_i}` of a
list of regular symbols with finite trace at a prime `p`, at every `α` with `0 < |α| < 1`. -/
theorem sublistsSpecialize_of_thin (thin : Theorem92AC) (hs : PrimeSet S) {I : Type}
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) {α : K} (hx : InDisc α) :
    CandidateI.Lifts.SublistsSpecialize (fun i => action hs (A i)) α := by
  intro J _ b
  exact specializes_of_thin thin hs (A ∘ b) (fun j l => reg (b j) l) hp
    (fin.subset (trace_comp A b p)) hx

/-- **Corollary `liftdegree`, case of Theorem `thin`**: one presentation of the family `F_{A_i}`,
chosen before the point, lifts every relation at every `α` with `0 < |α| < 1`. -/
theorem liftdegree_of_thin (thin : Theorem92AC) (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) :
    ∃ (J : Type) (fin : Fintype J)
      (B : @I4Base.Disc.Presentation K _ embed rational I (fun i => action hs (A i)) J fin),
      ∀ a (ha : InDisc a), B.LiftsAt a ha := by
  obtain ⟨J, inst, B, h⟩ := CandidateI.Lifts.liftdegree_of_sublists (fun i => action hs (A i))
    (fun i => ⟨S, solutions hs A reg i⟩)
  exact ⟨J, inst, B, fun a ha => h a ha (sublistsSpecialize_of_thin thin hs A reg hp fin ha)⟩

/-- **Corollary `homlift`, case of Theorem `thin`.** -/
theorem homlift_of_thin (thin : Theorem92AC) (hs : PrimeSet S) {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (A i l)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) (a : K) (ha : InDisc a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : MvPolynomial.eval₂Hom embed (fun j => j.elim 1
      (fun i => I4Base.Disc.value embed (action hs (A i)) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) (Polynomial K), Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      MvPolynomial.eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom
        (fun j => j.elim 1 fun i => action hs (A i)) Q = 0 :=
  CandidateI.Lifts.homlift_of_sublists (fun i => action hs (A i))
    (fun i => ⟨S, solutions hs A reg i⟩) a ha
    (sublistsSpecialize_of_thin thin hs A reg hp fin ha) P d hom rel

end
end CandidateI.Thin.Cons
