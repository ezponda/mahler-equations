import CandidateI.FacePrinted
import CandidateI.Lifts
import ArticleOne.I4BaseJetsR4

/-!
# Corollaries 2.5, 2.6 and 2.7 under the condition of Theorem 2.8 (`face`)

Article I, Section 2 (`operators.tex`, lines 353 to 355): "Corollaries 2.5 and 2.7 apply, since passing
to Euler derivatives preserves the support restriction."

* `FaceCondition B`: the hypothesis of Theorem 2.8 on the support of a list of symbols.
* `transformed`: it passes to the symbols `B_i^{[s_i]}` of the derivatives `θ^{s_i} F_{B_i}`.
* `liftdegree_face`, `homlift_face`: Corollaries 2.5 and 2.6.
* `euler_face`, `ordinary_face`: Corollary 2.7, for Euler and for ordinary derivatives.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Base.Run102 I4Base.Operators CandidateI.FacePrinted
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Face

variable {S : Alphabet} {L : Labels} {I : Type}

/-- The hypothesis of Theorem 2.8: distinct primes `p, q ∈ S`, `c > 0`, `C ≥ 1`, finitely many integers
`b_k > 1`, and every supported dilation satisfies (i), (ii) or (iii). -/
def FaceCondition (B : I → L → RowRing S) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∃ (m : ℕ) (b : Fin m → ℕ),
    (∀ k, 1 < b k) ∧ ∀ s, PrintedSupport B s → PrintedFace p q c C b s

theorem FaceCondition.of_support {J : Type} {L' : Labels} {B : I → L → RowRing S}
    {B' : J → L' → RowRing S} (h : FaceCondition B)
    (sub : ∀ s, PrintedSupport B' s → PrintedSupport B s) : FaceCondition B' := by
  obtain ⟨p, hp, q, hq, ne, c, C, pc, hC, m, b, hb, cond⟩ := h
  exact ⟨p, hp, q, hq, ne, c, C, pc, hC, m, b, hb, fun s hs => cond s (sub s hs)⟩

/-- The condition passes to sublists. -/
theorem FaceCondition.comp {J : Type} {B : I → L → RowRing S} (h : FaceCondition B) (a : J → I) :
    FaceCondition fun j => B (a j) :=
  h.of_support fun _ ⟨j, l, e, hs, nz⟩ => ⟨a j, l, e, hs, nz⟩

/-- "Passing to Euler derivatives preserves the support restriction." -/
theorem FaceCondition.transformed [Fintype I] {B : I → L → RowRing S} (h : FaceCondition B)
    (s : I → ℕ) : FaceCondition (transformedRows B s) := by
  refine h.of_support ?_
  rintro t ⟨i, j, e, ht, nz⟩
  unfold transformedRows at nz
  split at nz
  · rw [coeffEulerRow] at nz
    exact ⟨i, _, e, ht, right_ne_zero_of_mul nz⟩
  · exact absurd (map_zero _) nz

/-- Theorem 2.8 for the list `F_{B_i}`. -/
theorem face_values [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) {α : K} (hx : InDisc α) :
    Specializes (fun i => action hs (B i)) α := by
  obtain ⟨p, hp, q, hq, ne, c, C, pc, hC, m, b, hb, cond⟩ := h
  exact face_printed hs hx B reg (fun _ => rfl) hp hq ne pc hC b hb cond

theorem sublists [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) {α : K} (hx : InDisc α) :
    Lifts.SublistsSpecialize (fun i => action hs (B i)) α :=
  fun _ _ b => face_values hs (fun j => B (b j)) (fun j => reg (b j)) (h.comp b) hx

/-- **Corollary 2.5 (`liftdegree`) under the condition of Theorem 2.8.** One presentation of the list
modulo rational functions, chosen before the point, lifts every relation at every algebraic
`0 < |α| < 1`. Uses: none. -/
theorem liftdegree_face [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) :
    ∃ (J : Type) (fin : Fintype J)
      (R : @Disc.Presentation K _ embed rational I (fun i => action hs (B i)) J fin),
      ∀ a (ha : InDisc a), R.LiftsAt a ha := by
  obtain ⟨J, fin, R, lifts⟩ := Lifts.liftdegree_of_sublists (fun i => action hs (B i))
    fun i => ⟨S, solutions hs B reg i⟩
  exact ⟨J, fin, R, fun a ha => lifts a ha (sublists hs B reg h ha)⟩

/-- **Corollary 2.6 (`homlift`) under the condition of Theorem 2.8.** Uses: none. -/
theorem homlift_face [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) (a : K) (ha : InDisc a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1
      (fun i => Disc.value embed (action hs (B i)) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) (Polynomial K), Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom
        (fun j => j.elim 1 fun i => action hs (B i)) Q = 0 :=
  Lifts.homlift_of_sublists (fun i => action hs (B i)) (fun i => ⟨S, solutions hs B reg i⟩) a ha
    (sublists hs B reg h ha) P d hom rel

/-- **Corollary 2.7 (`jetcor`) under the condition of Theorem 2.8, Euler derivatives.** The values
`(θ^{s_i} F_{B_i})(α)` have as transcendence degree the rank of the classes `[B_i^{[s_i]}]`, and the affine
forms generate the ideal of relations, at every algebraic `0 < |α| < 1`. Here `transformedRows B s i` is
`B_i^{[s_i]}` and `eulerGerm hs B s α i` is the value. Uses: none. -/
theorem euler_face [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) (s : I → ℕ) {α : K}
    (hx : InDisc α) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (eulerGerm hs B s α))) =
      (I4Base.Operators.classRank (transformedRows B s) : Cardinal) ∧
    RingHom.ker (aeval (eulerGerm hs B s α)).toRingHom =
      Ideal.span (valueGenerators (transformedRows B s) (eulerGerm hs B s α)) := by
  have reg' := transformedRows_regular B reg s
  obtain ⟨_, y, vals, rank, ideal⟩ := face_values hs (transformedRows B s) reg' (h.transformed s) hx
  have yEq : y = eulerGerm hs B s α := by
    funext i
    rw [eulerGerm, actionEuler]
    exact (vals i).tsum_eq.symm
  rw [generatorEquality hs _ reg' vals] at ideal
  rw [yEq] at rank ideal
  exact ⟨rank.trans (congrArg Nat.cast (actionRank hs _ reg')), ideal⟩

open I4Base.JetTransport in
/-- **Corollary 2.7 (`jetcor`) under the condition of Theorem 2.8, ordinary derivatives**: the orders
for the function `F_{B_j}` are `0, …, m_j - 1`. The transcendence degree of the ordinary derivative values
is the rank of the same classes; the ideal of relations is the image of the ideal of `euler_face` under a
linear change of variables. Uses: none. -/
theorem ordinary_face [Fintype I] (hs : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (h : FaceCondition B) (m : I → ℕ) {α : K}
    (hx : InDisc α) :
    let B' := transformedRows (fun u : Initial m => B u.1) order
    let f := fun i => action hs (B i)
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinaryValue (m := m) f α))) =
        (I4Base.Operators.classRank B' : Cardinal) ∧
      ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
        RingHom.ker (aeval (ordinaryValue (m := m) f α)).toRingHom =
          Ideal.comap e.toAlgHom.toRingHom
            (Ideal.span (valueGenerators B' (eulerValue (m := m) f α))) := by
  dsimp only
  have conv (i : I) (k : ℕ) : Converges (euler k (action hs (B i))) :=
    converges (eulerSolutions hs B reg (fun _ => k) i)
  obtain ⟨e, fields, ker⟩ := jetIdeals m (fun i => action hs (B i)) conv α hx
  have both := euler_face hs (fun u : Initial m => B u.1) (fun u => reg u.1) (h.comp Sigma.fst) order hx
  have same : eulerGerm hs (fun u : Initial m => B u.1) order α =
      eulerValue (m := m) (fun i => action hs (B i)) α := rfl
  rw [same] at both
  rw [fields]
  exact ⟨both.1, e, ker.trans (congrArg (Ideal.comap e.toAlgHom.toRingHom) both.2)⟩

end CandidateI.Printed.Face
