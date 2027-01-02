import CandidateI.Thin.FinalStatement
import CandidateI.Thin.InvarianceS
import ArticleOne.I4DescensoPrintedRotClasses

/-!
# Theorem `thin` of Article I: the adapted basis

Article I, `papers/I/thin.tex`, Section `thinplan`, "The adapted basis": the span `W` of the
classes of a class basis `f_1, …, f_t` has a basis consisting of a basis of `W ∩ I_p`
(functions `𝐲`) completed by functions `𝐟`; the new functions are `K`-combinations of the
given ones, so their symbols are combinations of the given symbols.

* `fixedClasses p`: the classes of series fixed by all rotations `z ↦ ζ z` of `p`-power order
  (the space `I_p`; the class of a symbol is recorded by the class of its function modulo
  rational functions, `I4Base.Operators.actionCriterion`).
* `Adapted`: the properties of the adapted list used in the paper.
* `split_basis`: the linear algebra, with the matrix `T` and its inverse.
* `widen_*`: "Enlarge `S` to contain `p`" (and the conductors of the seeds): the same functions
  and the same support over a larger alphabet, and the traces.
* `adapted_exists`: the adapted list, with finite trace.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

/-! ### The space `I_p` -/

/-- The rotation `f(z) ↦ f(ζz)` on classes modulo rational functions. -/
def rotClass (ζ : K) : Classes →ₗ[K] Classes :=
  rational.mapQ rational (I4Descenso.Rotation.rescaleLinear ζ)
    (fun _ h => I4Descenso.Rotation.rescaleRational ζ h)

theorem rotClass_cl (ζ : K) (f : Series) : rotClass ζ (cl f) = cl (PowerSeries.rescale ζ f) := rfl

/-- The classes fixed by all rotations of `p`-power order. -/
def fixedClasses (p : ℕ) : Submodule K Classes where
  carrier := {x | ∀ (n : ℕ) (ζ : K), ζ ^ p ^ n = 1 → rotClass ζ x = x}
  add_mem' := by
    intro x y hx hy n ζ h
    rw [map_add, hx n ζ h, hy n ζ h]
  zero_mem' := fun n ζ _ => map_zero (rotClass ζ)
  smul_mem' := by
    intro c x hx n ζ h
    rw [map_smul, hx n ζ h]

/-- The class of `f` is fixed exactly when `f(ζz) − f(z)` is rational for every `ζ` of
`p`-power order. -/
theorem mem_fixedClasses (p : ℕ) (f : Series) :
    cl f ∈ fixedClasses p ↔ ∀ (n : ℕ) (ζ : K), ζ ^ p ^ n = 1 →
      PowerSeries.rescale ζ f - f ∈ rational := by
  refine forall_congr' fun n => forall_congr' fun ζ => forall_congr' fun _ => ?_
  rw [rotClass_cl]
  exact Submodule.Quotient.eq rational

/-! ### Linear algebra -/

section Linear
variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {J : Type} [Fintype J]
  [DecidableEq J]

/-- A basis of the span of an independent family adapted to a subspace `F`, with the matrix of
the change of basis and its inverse. -/
theorem split_basis (x : J → X) (li : LinearIndependent k x) (F : Submodule k X) :
    ∃ (a r : ℕ) (T : Fin a ⊕ Fin r → J → k) (T' : J → Fin a ⊕ Fin r → k),
      (∀ b b', ∑ j, T' b j * T j b' = if b = b' then 1 else 0) ∧
      LinearIndependent k (fun j => ∑ b, T j b • x b) ∧
      (∀ i, ∑ b, T (Sum.inl i) b • x b ∈ F) ∧
      LinearIndependent k (F.mkQ ∘ fun i => ∑ b, T (Sum.inr i) b • x b) := by
  let G : (J → k) →ₗ[k] X := Fintype.linearCombination k x
  have Gap (c : J → k) : G c = ∑ b, c b • x b := Fintype.linearCombination_apply k x c
  have Ginj : G.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Gap] at hc
    exact funext (Fintype.linearIndependent_iff.mp li c hc)
  let P : Submodule k (J → k) := F.comap G
  obtain ⟨Q, hQ⟩ := P.exists_isCompl
  let b₁ := Module.finBasis k P
  let b₂ := Module.finBasis k Q
  let bas := (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl P Q hQ)
  have inl (i) : bas (Sum.inl i) = b₁ i := by simp [bas]
  have inr (i) : bas (Sum.inr i) = b₂ i := by simp [bas]
  refine ⟨_, _, fun j => bas j, fun b j => bas.repr (Pi.single b 1) j, ?_, ?_, ?_, ?_⟩
  · intro b b'
    have h := congrFun (bas.sum_repr (Pi.single b (1 : k))) b'
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    refine h.trans ?_
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · have : (fun j => ∑ b, bas j b • x b) = G ∘ bas := funext fun j => (Gap _).symm
    rw [this]
    exact bas.linearIndependent.map' G Ginj
  · intro i
    rw [← Gap]
    change G (bas (Sum.inl i)) ∈ F
    rw [inl]
    exact (b₁ i).property
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : F.mkQ (G (∑ i, c i • (b₂ i : J → k))) = 0 := by
      rw [← hc, map_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, map_smul, inr]
      rw [Gap]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    have h2 : (∑ i, c i • (b₂ i : J → k)) ∈ P := h1
    have h3 : (∑ i, c i • (b₂ i : J → k)) ∈ Q :=
      Q.sum_mem fun i _ => Q.smul_mem _ (b₂ i).property
    have h4 : (∑ i, c i • (b₂ i : J → k)) = 0 :=
      (Submodule.mem_bot k).mp (hQ.disjoint.le_bot (Submodule.mem_inf.mpr ⟨h2, h3⟩))
    have h5 : ∑ i, c i • b₂ i = 0 := Subtype.ext (by simpa using h4)
    exact Fintype.linearIndependent_iff.mp b₂.linearIndependent c h5

end Linear

/-! ### Enlarging the alphabet -/

section Widen
variable {S S' : Alphabet} {L : Labels} {I : Type} (incl : S ⊆ S')

/-- The list over the larger alphabet. -/
def widenList (A : I → L → RowRing S) : I → L → RowRing S' :=
  fun i j => I4Descenso.PrintedRotation.widenSymbol incl (A i j)

theorem widen_regular {A : I → L → RowRing S} (reg : ∀ i j, RegularOperator S (A i j)) :
    ∀ i j, RegularOperator S' (widenList incl A i j) :=
  fun i j => I4Descenso.PrintedRotation.widenSymbol_regular incl (reg i j)

theorem widen_action (hs : PrimeSet S) (hs' : PrimeSet S') {A : I → L → RowRing S}
    (reg : ∀ i j, RegularOperator S (A i j)) (i : I) :
    action hs' (widenList incl A i) = action hs (A i) :=
  sum_congr rfl fun j _ => I4Descenso.PrintedRotation.widenOperate hs hs' incl (reg i j) (basisZero j.val)

theorem index_embDomain (a : S →₀ ℕ) :
    index S' (a.embDomain (Fam.incl incl)) = index S a := by
  rw [← dil_eq_index, ← dil_eq_index, Fam.dil_embDomain]

theorem widen_coeff (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff (a.embDomain (Fam.incl incl))
      (I4Descenso.PrintedRotation.widenSymbol incl B) = MvPowerSeries.coeff a B :=
  MvPowerSeries.coeff_embDomain_rename (Fam.incl incl) B a

theorem widen_coeff_zero (B : RowRing S) {c : S' →₀ ℕ}
    (h : c ∉ Set.range (Finsupp.embDomain (M := ℕ) (Fam.incl incl))) :
    MvPowerSeries.coeff c (I4Descenso.PrintedRotation.widenSymbol incl B) = 0 := by
  refine MvPowerSeries.coeff_rename_eq_zero (Fam.incl incl) B fun hb => h ?_
  obtain ⟨b, rfl⟩ := hb
  exact ⟨b, Finsupp.embDomain_eq_mapDomain _ _⟩

theorem widen_support (A : I → L → RowRing S) : listSupport (widenList incl A) = listSupport A := by
  ext n
  constructor
  · rintro ⟨i, j, a, h, rfl⟩
    by_cases ha : a ∈ Set.range (Finsupp.embDomain (M := ℕ) (Fam.incl incl))
    · obtain ⟨b, rfl⟩ := ha
      exact ⟨i, j, b, fun z => h ((widen_coeff incl (A i j) b).trans z), index_embDomain incl b⟩
    · exact absurd (widen_coeff_zero incl (A i j) ha) h
  · rintro ⟨i, j, a, h, rfl⟩
    exact ⟨i, j, a.embDomain (Fam.incl incl),
      fun z => h ((widen_coeff incl (A i j) a).symm.trans z), (index_embDomain incl a).symm⟩

end Widen

/-! ### The support of a list -/

section Support
variable {S : Alphabet} {L : Labels} {I J : Type}

theorem listSupport_smooth (hs : PrimeSet S) (A : I → L → RowRing S) :
    Fam.Smooth S (listSupport A) := by
  rintro n ⟨i, j, a, -, rfl⟩
  rw [← dil_eq_index]
  exact ⟨Fam.dil_ne_zero S hs a, Fam.dil_smooth S hs a⟩

/-- Symbols that are combinations of the given ones have their support in that of the list. -/
theorem listSupport_combination [Fintype I] (A : I → L → RowRing S) (T : J → I → K) :
    listSupport (fun j l => ∑ i, T j i • A i l) ⊆ listSupport A := by
  rintro n ⟨j, l, a, h, rfl⟩
  rw [map_sum] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [MvPowerSeries.coeff_smul] at hi
  exact ⟨i, l, a, right_ne_zero_of_mul hi, rfl⟩

theorem regular_combination [Fintype I] {A : I → L → RowRing S}
    (reg : ∀ i j, RegularOperator S (A i j)) (T : I → K) (l : L) :
    RegularOperator S (∑ i, T i • A i l) := by
  obtain ⟨D, N, one, h⟩ := commonVector A reg
  refine ⟨∑ i, T i • N i l, D, one, ?_⟩
  simp only [Finset.mul_sum, mul_smul_comm, h]
  change (∑ i, T i • rowInclusion S (N i l)) = rowInclusion S (∑ i, T i • N i l)
  simp only [map_sum, map_smul]

end Support

/-! ### The adapted list -/

/-- The list `(𝐲, 𝐟)` adapted to `p`: regular symbols over seeds with conductors supported on
`S`, independent classes, the classes of `𝐲` in `I_p` and those of `𝐟` independent modulo
`I_p`. -/
structure Adapted {S : Alphabet} (hs : PrimeSet S) (p : ℕ) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) : Prop where
  regular : ∀ j l, RegularOperator S (B j l)
  conductor : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S
  independent : LinearIndependent K (fun j => cl (action hs (B j)))
  fixed : ∀ i, cl (action hs (B (Sum.inl i))) ∈ fixedClasses p
  free : LinearIndependent K
    ((fixedClasses p).mkQ ∘ fun i => cl (action hs (B (Sum.inr i))))

/-- The alphabet `S ∪ {p}` together with the primes of the conductors of the seeds. -/
def enlarge (S : Alphabet) (L : Labels) (p : ℕ) : Alphabet :=
  insert p (S ∪ L.biUnion I4Descenso.PrintedRotation.labelPrimes)

theorem enlarge_prime {S : Alphabet} (hs : PrimeSet S) (L : Labels) {p : ℕ} (hp : p.Prime) :
    PrimeSet (enlarge S L p) := by
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact hp
  · rcases mem_union.mp hq with hq | hq
    · exact hs q hq
    · obtain ⟨j, -, h⟩ := mem_biUnion.mp hq
      exact I4Descenso.PrintedRotation.labelPrimes_prime j q h

theorem trace_finite_widen {S S' : Alphabet} (hs : PrimeSet S) (incl : S ⊆ S') {L : Labels}
    {I : Type} (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S') (fin : (trace A p).Finite) :
    (Fam.limSupport S' (listSupport A) ∩ {y | y ⟨p, hp⟩ = 0}).Finite := by
  have sm : ∀ s ∈ listSupport A, s.primeFactors ⊆ S := fun s h => (listSupport_smooth hs A s h).2
  rw [Fam.limSupport_extend incl sm]
  refine (fin.image (Fam.extZero (S := S) (S' := S'))).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
  refine ⟨x, ⟨by rw [limitingSupport_eq]; exact hx, fun h => ?_⟩, rfl⟩
  have : Fam.extZero x (⟨p, hp⟩ : S') = x ⟨p, h⟩ := by simp [Fam.extZero, h]
  rw [← this]
  exact h0

/-- **The adapted basis.** For a list `A` with finite trace at `p` and a sublist `B₀` whose
classes are independent, there are an alphabet `S' ⊃ S ∪ {p}`, an adapted list `B` over `S'`
with finite trace at `p`, and an invertible matrix `T'` (with inverse `T`) expressing the
functions of the sublist as combinations of the functions of `B`. -/
theorem adapted_exists {S : Alphabet} (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j)) {p : ℕ} (hp : p.Prime)
    (fin : (trace A p).Finite) (B₀ : Finset I)
    (li : LinearIndependent K (fun b : ↥B₀ => cl (action hs (A b.val)))) :
    ∃ (S' : Alphabet) (hs' : PrimeSet S') (hpS : p ∈ S') (a r : ℕ)
      (B : Fin a ⊕ Fin r → L → RowRing S') (T : Fin a ⊕ Fin r → ↥B₀ → K)
      (T' : ↥B₀ → Fin a ⊕ Fin r → K), Adapted hs' p B ∧
      (∀ b b', ∑ j, T' b j * T j b' = if b = b' then 1 else 0) ∧
      (∀ b : ↥B₀, ∑ j, T' b j • action hs' (B j) = action hs (A b.val)) ∧
      (Fam.limSupport S' (listSupport B) ∩ {y | y ⟨p, hpS⟩ = 0}).Finite := by
  let S' := enlarge S L p
  have incl : S ⊆ S' := subset_union_left.trans (subset_insert _ _)
  have hs' : PrimeSet S' := enlarge_prime hs L hp
  have hpS : p ∈ S' := mem_insert_self _ _
  let A' : ↥B₀ → L → RowRing S' := fun b => widenList incl A b.val
  have reg' : ∀ b j, RegularOperator S' (A' b j) := fun b j => widen_regular incl reg b.val j
  have act (b : ↥B₀) : action hs' (A' b) = action hs (A b.val) := widen_action incl hs hs' reg b.val
  obtain ⟨a, r, T, T', inv, ind, fixed, free⟩ := split_basis _ li (fixedClasses p)
  let B : Fin a ⊕ Fin r → L → RowRing S' := fun j l => ∑ b, T j b • A' b l
  have actB (j) : action hs' (B j) = ∑ b, T j b • action hs (A b.val) := by
    refine (actionCombination hs' A' (T j)).trans (sum_congr rfl fun b _ => ?_)
    rw [act]
  have clB (j) : cl (action hs' (B j)) = ∑ b, T j b • cl (action hs (A b.val)) := by
    rw [actB, map_sum]
    exact sum_congr rfl fun b _ => map_smul _ _ _
  refine ⟨S', hs', hpS, a, r, B, T, T', ⟨?_, ?_, ?_, ?_, ?_⟩, inv, ?_, ?_⟩
  · exact fun j l => regular_combination reg' (T j) l
  · intro l h e
    refine subset_trans ?_ (subset_union_right.trans (subset_insert _ _))
    refine subset_trans ?_ (subset_biUnion_of_mem I4Descenso.PrintedRotation.labelPrimes l.property)
    rw [e]
    exact subset_rfl
  · rw [funext clB]
    exact ind
  · intro i
    rw [clB]
    exact fixed i
  · rw [show (fun i => cl (action hs' (B (Sum.inr i)))) =
      fun i => ∑ b, T (Sum.inr i) b • cl (action hs (A b.val)) from funext fun i => clB _]
    exact free
  · intro b
    simp_rw [actB, smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [← sum_smul, inv, ite_smul, one_smul, zero_smul]
    simp
  · refine (trace_finite_widen hs incl A hpS fin).subset (Set.inter_subset_inter_left _ ?_)
    refine Fam.limSupport_mono S' ?_
    rw [← widen_support incl A]
    refine (listSupport_combination A' T).trans ?_
    rintro n ⟨b, l, c, h, e⟩
    exact ⟨b.val, l, c, h, e⟩

end
end CandidateI.Thin.Final
