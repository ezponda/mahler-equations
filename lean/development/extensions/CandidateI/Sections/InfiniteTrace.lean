import CandidateI.Trace.Recognize
import CandidateI.Thin.ConsLifts
import CandidateI.PairconesPrinted
import CandidateI.PrincipalFamily
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Article I, Section 17, open case (5): an infinite trace has Hausdorff dimension at least one

* `infinite_trace`: by Proposition 9.3 an infinite trace at `p ∈ S` has a connected component with two distinct
  points; some coordinate projection of that component contains an interval of positive length; so the trace has
  Hausdorff dimension at least one.
* `RankEquality`, `ConjectureC`: the equality of Conjecture C and the conjecture.
* `UnrestrictedExtension`: the rank formula in the complex disc for the lists without a strict cover that have a trace
  of positive dimension at one prime.
* `conjectureC_of_extension`: an implication between open statements, neither of them proved: the extension implies
  Conjecture C, given the rank formula under a strict cover (`StrictCoverRank`, Theorem 6.3) as a hypothesis; Theorem 9.2 is
  used as proved. The version from input (a) alone is in `CandidateI.Sections.InfiniteTraceInputs`.
No external input is used in this module.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Trace.Recognize
open scoped Classical

namespace CandidateI.Sections
noncomputable section

variable {S : Alphabet} {L : Labels} {I : Type}

/-- **Section 17, open case (5)**: "By Proposition 9.3, an infinite trace has a connected component containing two
distinct points. Some coordinate projection of that component contains an interval of positive length, so the trace
has Hausdorff dimension at least one."
Uses: none. Difference: none (the metric is the maximum metric of `ℝ^S`, which has the same Hausdorff dimension as the
Euclidean one). -/
theorem infinite_trace [Fintype I] (hs : PrimeSet S) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p ∈ S) (inf : (trace A p).Infinite) :
    ∃ x ∈ trace A p, ∃ y ∈ connectedComponentIn (trace A p) x, y ≠ x ∧
      (∃ (ℓ : S) (u v : ℝ), u < v ∧
        Set.Icc u v ⊆ (fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x) ∧
      1 ≤ dimH (trace A p) := by
  obtain ⟨Q, N, one, eq⟩ := commonVector A reg
  have tf := (recognize hs A Q one (fun i j => ⟨N i j, eq i j⟩) hp).2.1.out 1 2
  have dis : ¬ IsTotallyDisconnected (trace A p) := fun h => inf (tf.2 h)
  obtain ⟨C, sub, pre, non⟩ : ∃ C ⊆ trace A p, IsPreconnected C ∧ ¬ C.Subsingleton := by
    by_contra h
    refine dis fun t ht pt => ?_
    by_contra nt
    exact h ⟨t, ht, pt, nt⟩
  obtain ⟨x, hx, y, hy, ne⟩ := Set.not_subsingleton_iff.1 non
  have big : C ⊆ connectedComponentIn (trace A p) x := pre.subset_connectedComponentIn hx sub
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, x ℓ ≠ y ℓ := by
    by_contra h
    exact ne (funext fun ℓ => not_not.1 fun hn => h ⟨ℓ, hn⟩)
  have proj : IsPreconnected ((fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x) :=
    isPreconnected_connectedComponentIn.image _ (continuous_apply ℓ).continuousOn
  have mx : x ℓ ∈ (fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x := ⟨x, big hx, rfl⟩
  have my : y ℓ ∈ (fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x := ⟨y, big hy, rfl⟩
  have icc : ∃ u v : ℝ, u < v ∧
      Set.Icc u v ⊆ (fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x := by
    rcases lt_or_gt_of_ne hℓ with h | h
    · exact ⟨x ℓ, y ℓ, h, proj.Icc_subset mx my⟩
    · exact ⟨y ℓ, x ℓ, h, proj.Icc_subset my mx⟩
  refine ⟨x, sub hx, y, big hy, Ne.symm ne, ⟨ℓ, icc⟩, ?_⟩
  obtain ⟨u, v, uv, hI⟩ := icc
  have lip : LipschitzWith 1 (fun w : S → ℝ => w ℓ) := LipschitzWith.eval ℓ
  have d1 : dimH (Set.Icc u v) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact Set.nonempty_Ioo.2 uv)]
    simp
  calc (1 : ENNReal) = dimH (Set.Icc u v) := d1.symm
    _ ≤ dimH ((fun w : S → ℝ => w ℓ) '' connectedComponentIn (trace A p) x) := dimH_mono hI
    _ ≤ dimH (connectedComponentIn (trace A p) x) := lip.dimH_image_le _
    _ ≤ dimH (trace A p) := dimH_mono (connectedComponentIn_subset _ _)

/-! ### Conjecture C from an unrestricted extension of Theorem 9.2 -/

/-- The equality of Conjecture C for the list `f` at `α`, in the given complex embedding; `f_i(α)` is the sum of the
series. -/
def RankEquality [Fintype I] (f : I → Series) (α : K) : Prop :=
  let y : I → ℂ := fun i => ∑' n, embed (PowerSeries.coeff n (f i)) * embed α ^ n
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
    (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal)

/-- The statement of **Conjecture C** (Rank preservation), an open statement, not proved: for
`f_1, …, f_t ∈ 𝓕` and `α ∈ K`, `0 < |α| < 1`. -/
def ConjectureC : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, ∃ S, SolutionOn S (f i)) →
    ∀ α : K, α ≠ 0 → ‖embed α‖ < 1 → RankEquality f α

theorem rankEquality_of_specializes [Fintype I] {f : I → Series} {α : K} (h : Specializes f α) :
    RankEquality f α := by
  obtain ⟨-, y, hy, rank, -⟩ := h
  have e : (fun i => ∑' n, embed (PowerSeries.coeff n (f i)) * embed α ^ n) = y :=
    funext fun i => (hy i).tsum_eq
  change Algebra.trdeg K (IntermediateField.adjoin K (Set.range
    fun i => ∑' n, embed (PowerSeries.coeff n (f i)) * embed α ^ n)) = (classRank f : Cardinal)
  rw [e]
  exact rank

/-- The hypothesis of Theorem 6.3: finitely many regions `x ≥ b_i`, `b_i ∈ [0, ∞)^S`, `‖b_i‖₁ ≤ 1`, of total cost
`∑ (1 - ‖b_i‖₁) < 1`, cover the limiting support of the list. -/
def StrictCover (A : I → L → RowRing S) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → S → ℝ), (∀ i p, 0 ≤ b i p) ∧ (∀ i, ∑ p, b i p ≤ 1) ∧
    ∑ i, (1 - ∑ p, b i p) < 1 ∧
    ∀ x, PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport A) x → ∃ i, ∀ p, b i p ≤ x p

/-- A property of a list of regular symbols over `S` (seeds with conductors supported on `S`) and a point of the
punctured complex disc: the rank formula. -/
def RankFor (P : ∀ {S : Alphabet} {L : Labels} {I : Type}, (I → L → RowRing S) → Prop) : Prop :=
  ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (I : Type) [Fintype I] (A : I → L → RowRing S),
    (∀ i j, RegularOperator S (A i j)) →
    (∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S) → P A →
    ∀ α : K, α ≠ 0 → ‖embed α‖ < 1 → RankEquality (fun i => action hs (A i)) α

/-- The rank formula under a strict cover: the conclusion of Theorem 6.3 (and of Theorem 8.1) on ranks. -/
def StrictCoverRank : Prop := RankFor fun A => StrictCover A

/-- An open statement, not proved: an unrestricted extension of Theorem 9.2, for rank in the
complex disc: the finite trace is replaced by a trace of positive dimension at one prime, for the
lists without a strict cover. -/
def UnrestrictedExtension : Prop :=
  RankFor fun A => ¬ StrictCover A ∧ ∃ p : ℕ, p.Prime ∧ 0 < dimH (trace A p)

/-- An implication between two open statements; neither Conjecture C nor the extension is proved.
**Section 17, open case (5)**: "Thus even for rank in the complex disc an unrestricted extension would settle
Conjecture C, by Theorems 8.1 and 9.2." Theorem 9.2(a) is used as proved (`thin_ac_proved`); the rank formula under a
strict cover is the hypothesis `cover`. -/
theorem conjectureC_of_extension (cover : StrictCoverRank) (ext : UnrestrictedExtension) :
    ConjectureC := by
  intro I _ f hf α nz lt
  choose S₀ sol using hf
  choose hS z P hP allowed using sol
  obtain ⟨T, hT, L, B, -, cnd, reg, e⟩ := CandidateI.PrincipalFamily.symbols S₀ hS f
    (fun i => applyOp (S₀ i) (P i) (f i)) P hP z allowed (fun _ => rfl)
  have cnd' : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ T :=
    fun l h hl => cnd h (hl ▸ l.property)
  have e' : f = fun i => action hT (B i) := funext e
  rw [e']
  by_cases sc : StrictCover B
  · exact cover T hT L I B reg cnd' sc α nz lt
  · obtain ⟨p, prime, h⟩ : ∃ p : ℕ, p.Prime ∧ ((trace B p).Finite ∨ 0 < dimH (trace B p)) := by
      by_cases ne : T.Nonempty
      · obtain ⟨p, hp⟩ := ne
        refine ⟨p, hT p hp, (trace B p).finite_or_infinite.imp_right fun inf => ?_⟩
        obtain ⟨-, -, -, -, -, -, d⟩ := infinite_trace hT B reg hp inf
        exact one_pos.trans_le d
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 ne
        have : IsEmpty ((∅ : Alphabet) : Finset ℕ) := ⟨fun x => absurd x.property (Finset.notMem_empty _)⟩
        exact ⟨2, Nat.prime_two, Or.inl (Set.toFinite _)⟩
    rcases h with fin | pos
    · exact rankEquality_of_specializes
        (CandidateI.Thin.Cons.specializes_of_thin thin_ac_proved hT B reg prime fin ⟨nz, lt⟩)
    · exact ext T hT L I B reg cnd' ⟨sc, p, prime, pos⟩ α nz lt

end
end CandidateI.Sections
