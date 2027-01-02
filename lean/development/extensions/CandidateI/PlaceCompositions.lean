import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.SparsePlaceRank
import CandidateI.PowersCases
import ArticleOne.I4BaseSeedBoxJets

/-!
# Three corollaries of Article I at every contracting place

Compositions of Theorem A(3) at every contracting place (`CandidateI.SparsePlaceRank`) with the
formal part of three corollaries whose values were stated only at a complex embedding.

* `firstpowers_iota`: Corollary `firstpowers`, the case of Proposition `grid:convex` in which only
  the `ι`-entry of `B` is nonzero;
* `scalar_polynomial`: Corollary `scalar`, the sentence on values, for a polynomial right-hand
  side (the case `dim L(P) ≤ 2` is `CandidateI.Places.scalarAtPlace`); `scalar_marked`: the same
  under the Pisot-Salem condition, in the given complex embedding;
* `rectangle_iota`: Corollary `rectangle`, the case `Θ = ι`: translates, and ordinary derivatives of
  the translates through any order; `rectangle_iota_euler` is the same for Euler derivatives.
* `rectangle_small`: Corollary `rectangle`, the case `|T| ≤ 2` with any seed.

The two cases of `rectangle` have one proof, `rectangle_of_specialization`, whose hypothesis is the
specialization theorem: Theorem A(3) at places for `ι`, Theorem A(1) at places
(`I4Contacto.Run102.firstAtPlace`) for `|T| ≤ 2`.

A place is a place `v` of a number field `E` with an embedding `φ` of `ℚ̄` into its evaluation field;
contracting means `0 < ‖φ α‖ < 1`. External input: none for `rectangle_small`, (a) of the paper for
`scalar_marked`, and for the others (b), through
`Port103.realQ : I4Base.AllPrimeLogs`, as in `CandidateI.SparsePlaceRank`. The theorems
`...OfRealQ` take that statement as an argument; the closed theorems apply them to `Port103.realQ`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.PlaceCompositions
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open MvPolynomial
open scoped Classical

/-! ### Corollary `firstpowers`, only the `ι`-entry nonzero -/

section FirstPowers
open BetaI CandidateI.Powers CandidateI.PowersCases
variable {E : Type} [Field E] [NumberField E] {S : Alphabet} {Λ : Labels} {α : K}

/-- The dilates of `F_B` specialize at every contracting place, if only the `ι`-entry of `B` is
nonzero. -/
theorem spec_iota (mat : I4Base.AllPrimeLogs)
    (hs : PrimeSet S) (B : Λ → RowRing S) (P : PowerBasis.Pol S) (hP : P ≠ 0)
    (clear : ∀ j, ∃ b : PowerBasis.Pol S, (P : RowRing S) * B j = b)
    (iota : ∀ j : Λ, j.val ≠ none → B j = 0) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {T : Finset ℕ} (pos : ∀ n ∈ T, 0 < n) (sub : ∀ n ∈ T, n.primeFactors ⊆ S) :
    DilatesSpecialize φ α (action hs B) T := by
  have lab (n : ℕ) : ∃ e : Expn S, n ∈ T → index S e = n := by
    by_cases h : n ∈ T
    · obtain ⟨e, he⟩ := indexCovers hs (pos n h) (sub n h)
      exact ⟨e, fun _ => he⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose u hu using lab
  have unfoldShift (n : ↥T) (j : Λ) : PowerBasis.shift B u n.val j =
      (PowerBasis.term (u n.val) : RowRing S) * B j := rfl
  have sol (n : ↥T) : PolynomialSolution S (action hs (PowerBasis.shift B u n.val)) := by
    refine polynomialSolution_iota hs _ P hP (fun j => ?_) (fun j hj => ?_)
    · obtain ⟨w, hw⟩ := clear j
      exact ⟨PowerBasis.term (u n.val) * w, by
        rw [unfoldShift, mul_left_comm, hw, MvPolynomial.coe_mul]⟩
    · rw [unfoldShift, iota j hj, mul_zero]
  have h := SparsePlace.placeOfRealQ mat hs sol v φ nz lt
  have e : (fun n : ↥T => action hs (PowerBasis.shift B u n.val)) =
      fun n => ArticleI.V n.val (action hs B) :=
    funext fun n => PowerBasis.shiftEq hs B u n.val (hu n n.2)
  rw [e] at h
  exact h

/-- **Corollary `firstpowers`, only the `ι`-entry of `B` nonzero, at every contracting place**, from
(b). See `firstpowers_iota`. -/
theorem firstpowers_iotaOfRealQ (mat : I4Base.AllPrimeLogs)
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (iota : ∀ j : Λ, j.val ≠ none → B j = 0)
    (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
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
          Ideal.span {p | ∃ m ∈ Icc 1 (N / index S a), p = row P N m (k m)}) := by
  have hP : P ≠ 0 := by rintro rfl; simp at unit
  have clear (j : Λ) : ∃ b : PowerBasis.Pol S, (P : RowRing S) * B j = b :=
    Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
  have spec (T : Finset ℕ) (hT : T ⊆ Icc 1 N) : DilatesSpecialize φ α (action hs B) T :=
    spec_iota mat hs B P hP clear iota v φ nz lt (fun n hn => (mem_Icc.mp (hT hn)).1)
      (fun n hn => sub n (hT hn))
  exact ⟨degree_of hs B den num eq red P lcm unit a ha pa N sub φ α (spec _ subset_rfl),
    basis_of hs B den num eq red P lcm unit a ha pa N sub φ α spec,
    ideal_of hs B den num eq red P lcm unit a ha pa N sub φ lt (spec _ subset_rfl)⟩

/-- **Corollary `firstpowers`, only the `ι`-entry of `B` nonzero, at every contracting place.** Let
`B j = num j / den j` in lowest terms, `P` (the printed `Δ`) the least common multiple of the
denominators with `P(0) = 1`, `B j = 0` at every seed other than `ι`, `a` the exponent of `P` with the
largest index `D = s(a)`, and let `S` contain the primes up to `N`. At every place with
`0 < ‖φ α‖ < 1` the values `F_B(α ^ n)`, `1 ≤ n ≤ N`, have transcendence degree `N - ⌊N / D⌋` over `K`,
those with `D ∤ n` form a transcendence basis, and the rows `m ≤ N / D` generate the ideal of relations. -/
theorem firstpowers_iota [ExternalInput.Logarithms]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (iota : ∀ j : Λ, j.val ≠ none → B j = 0)
    (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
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
  firstpowers_iotaOfRealQ Port103.realQ hs B den num eq red P lcm unit iota a ha pa N sub v φ nz lt

end FirstPowers

/-! ### Corollary `scalar`, values, polynomial right-hand side -/

section Scalar
variable {E : Type} [Field E] [NumberField E] {S : Alphabet} {L : Labels} {g : Series} {α : K}

/-- **Corollary `scalar`, values, for a polynomial right-hand side, at every contracting place**, from
(b). See `scalar_polynomial`. -/
theorem scalar_polynomialOfRealQ (mat : I4Base.AllPrimeLogs) (hs : PrimeSet S)
    {P : MvPolynomial S K} (hp : P ≠ 0) (A : L → MvPolynomial S K)
    (z : PowerSeries.constantCoeff g = 0) (eq : applyOp S P g = expression S L A)
    (R : Polynomial K) (poly : applyOp S P g = (R : Series)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Absolute φ (φ α) g (Places.placeValue φ α g) ∧
      ((∃ k : K, Places.placeValue φ α g = φ k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → @Transcendental K _ _ _ φ.toAlgebra (Places.placeValue φ α g)) := by
  let _ := φ.toAlgebra
  have sol (_ : Unit) : PolynomialSolution S g := ⟨hs, z, P, hp, R, poly⟩
  have abs : Absolute φ (φ α) g (Places.placeValue φ α g) :=
    Places.absolute (f := fun _ : Unit => g) hs (fun i => I4Base.solution (sol i)) φ lt ()
  have loc := SparsePlace.placeOfRealQ (f := fun _ : Unit => g) mat hs sol v φ nz lt
  have rat := scalarRational hs hp z eq
  have trans (h : g ∉ rational) : Transcendental K (Places.placeValue φ α g) := by
    have li : LinearIndependent K (cl ∘ fun _ : Unit => g) :=
      linearIndependent_unique_iff.mpr fun e =>
        h ((Submodule.Quotient.mk_eq_zero rational).mp e)
    have hker := loc.2
    rw [Powers.span_generators_eq_bot α li] at hker
    have alg : AlgebraicIndependent K (values51 φ α fun _ : Unit => g) :=
      algebraicIndependent_iff_ker_eq_bot.mpr hker
    exact alg.transcendental ()
  refine ⟨abs, ⟨?_, ?_⟩, rat, fun nd => trans (mt rat.mp nd)⟩
  · rintro ⟨k, hk⟩
    by_contra nr
    have tr := trans nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hg
    obtain ⟨k, hk⟩ := I4Descenso.Specialization.regularAt φ hg abs.1 abs.2
    exact ⟨k, I4Descenso.Specialization.regularSum φ hk abs.1 abs.2⟩

/-- **Corollary `scalar`, values, for a polynomial right-hand side, at every contracting place.** Let
`P ≠ 0`, `g(0) = 0` and `P(V) g = R = ∑_Θ A_Θ(V) Θ` with `R` a polynomial. At every place with
`0 < ‖φ α‖ < 1` the series converges absolutely at `φ α` to `g(α)`; `g(α) ∈ K` iff `g ∈ K(z)` iff
`P ∣ A_Θ` for every `Θ`; and if divisibility fails, `g(α)` is transcendental over `K`. -/
theorem scalar_polynomial [ExternalInput.Logarithms] (hs : PrimeSet S)
    {P : MvPolynomial S K} (hp : P ≠ 0) (A : L → MvPolynomial S K)
    (z : PowerSeries.constantCoeff g = 0) (eq : applyOp S P g = expression S L A)
    (R : Polynomial K) (poly : applyOp S P g = (R : Series)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Absolute φ (φ α) g (Places.placeValue φ α g) ∧
      ((∃ k : K, Places.placeValue φ α g = φ k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → @Transcendental K _ _ _ φ.toAlgebra (Places.placeValue φ α g)) :=
  scalar_polynomialOfRealQ Port103.realQ hs hp A z eq R poly v φ nz lt

/-- **Corollary `scalar`, values, under the Pisot-Salem condition (PS), in the given complex
embedding.** `P`, `A`, `g` as in `scalar_polynomial`, with any right-hand side; `printedMark α e`
(`ArticleOne/I4BaseMain.lean`) is (PS) with the exponent `e`; it contains `0 < |α| < 1`.
External input: (a) of the paper. -/
theorem scalar_marked [ExternalInput.Evertse] (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff g = 0)
    (eq : applyOp S P g = expression S L A) {e : ℕ} (mark : printedMark α e) :
    ((∃ k : K, germ g (embed α) = embed k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → Transcendental K (germ g (embed α))) :=
  PrimitiveSeeds.scalarValue hs hp A z eq mark.1 (Or.inl ⟨e, mark⟩)

end Scalar

/-! ### Corollary `rectangle`: the common proof, the seed `ι`, and at most two primes -/

section Change
variable {F : Type} [NormedField F] {φ : K →+* F} {α : K} {J : Type}

/-- Values of `z i = a i y i + b i y (p i)` through the triangular substitution `stepEquiv`. -/
theorem stepValues (d : J → ℕ) (p : J → J) (a b : J → K) (nz : ∀ i, a i ≠ 0) {y z : J → F}
    (h : ∀ i, z i = φ (a i) * y i + if d (p i) < d i then φ (b i) * y (p i) else 0) :
    letI := φ.toAlgebra
    (aeval y : MvPolynomial J K →ₐ[K] F).comp (JetTransport.stepEquiv d p a b nz).toAlgHom =
      aeval z := by
  let _ := φ.toAlgebra
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, aeval_X]
  change aeval y (aeval (JetTransport.stepPolynomials d p a b) (X i)) = z i
  rw [aeval_X, h, JetTransport.stepPolynomials]
  split <;> simp [RingHom.algebraMap_toAlgebra]

/-- An invertible polynomial substitution does not change the field generated by the values. -/
theorem fieldsOfChange {y z : J → F} (e : MvPolynomial J K ≃ₐ[K] MvPolynomial J K) :
    letI := φ.toAlgebra
    (aeval y : MvPolynomial J K →ₐ[K] F).comp e.toAlgHom = aeval z →
    IntermediateField.adjoin K (Set.range z) = IntermediateField.adjoin K (Set.range y) := by
  let _ := φ.toAlgebra
  intro eq
  have one {u v : J → F} (G : MvPolynomial J K →ₐ[K] MvPolynomial J K)
      (h : (aeval u : MvPolynomial J K →ₐ[K] F).comp G = aeval v) :
      IntermediateField.adjoin K (Set.range v) ≤ IntermediateField.adjoin K (Set.range u) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    have ej := DFunLike.congr_fun h (X j)
    rw [AlgHom.comp_apply, aeval_X] at ej
    rw [← ej]
    have mem : aeval u (G (X j)) ∈ Algebra.adjoin K (Set.range u) := by
      rw [← aeval_range]
      exact ⟨_, rfl⟩
    exact (Algebra.adjoin_le (S := (IntermediateField.adjoin K (Set.range u)).toSubalgebra)
      (IntermediateField.subset_adjoin K _)) mem
  apply le_antisymm (one e.toAlgHom eq)
  apply one e.symm.toAlgHom
  rw [← eq, AlgHom.comp_assoc]
  simp

variable {m : ℕ}

/-- The mixed orders `z (z - 1) ⋯ (z - r + 1) θ^{k - r}`, by induction on `r`. -/
theorem weightedValues (g : J → Series) {y : J × Fin m → F}
    (hy : ∀ i, HasSum (placeTerm φ (φ α) (euler i.2.val (g i.1))) (y i)) (r : ℕ) :
    letI := φ.toAlgebra
    ∃ (e : MvPolynomial (J × Fin m) K ≃ₐ[K] MvPolynomial (J × Fin m) K) (z : J × Fin m → F),
      (∀ i, HasSum (placeTerm φ (φ α) (I4Base.weighted r i.2.val (g i.1))) (z i)) ∧
      (aeval y : MvPolynomial (J × Fin m) K →ₐ[K] F).comp e.toAlgHom = aeval z := by
  let _ := φ.toAlgebra
  induction r with
  | zero =>
    refine ⟨AlgEquiv.refl, y, fun i => ?_, ?_⟩
    · rw [weighted_zero]
      exact hy i
    · apply algHom_ext
      intro i
      simp
  | succ r ih =>
    obtain ⟨e, z, vals, ev⟩ := ih
    let b (i : J × Fin m) : K := if r < i.2.val then -(r : K) else 0
    let w (i : J × Fin m) : F := z i + if r < i.2.val then φ (-(r : K)) * z (predJet i) else 0
    let T := JetTransport.stepEquiv (fun i : J × Fin m => i.2.val) predJet (fun _ => 1) b
      (fun _ => one_ne_zero)
    refine ⟨T.trans e, w, fun i => ?_, ?_⟩
    · rw [weighted_next]
      by_cases h : r < i.2.val
      · have s := (vals i).add ((vals (predJet i)).mul_left (φ (-(r : K))))
        have same : placeTerm φ (φ α) (I4Base.weighted r i.2.val (g i.1) +
            (-(r : K)) • I4Base.weighted r (i.2.val - 1) (g i.1)) = fun n =>
            placeTerm φ (φ α) (I4Base.weighted r i.2.val (g i.1)) n +
              φ (-(r : K)) *
                placeTerm φ (φ α) (I4Base.weighted r (predJet i).2.val (g (predJet i).1)) n := by
          funext n
          change _ = _ + _ * placeTerm φ (φ α) (I4Base.weighted r (i.2.val - 1) (g i.1)) n
          simp only [placeTerm, map_add, map_smul, smul_eq_mul, map_mul, add_mul, mul_assoc]
        rw [ite_eq_left h, same]
        simpa only [w, ite_eq_left h] using s
      · simpa only [w, ite_eq_right h, add_zero] using vals i
    · change (aeval y).comp (e.toAlgHom.comp T.toAlgHom) = aeval w
      rw [← AlgHom.comp_assoc, ev]
      apply stepValues
      intro i
      by_cases h : r < i.2.val
      · have d : (predJet i).2.val < i.2.val := by
          change i.2.val - 1 < i.2.val
          omega
        simp only [w, b, ite_eq_left h, ite_eq_left d, map_one, one_mul]
      · simp only [w, b, ite_eq_right h, map_one, one_mul, map_zero, zero_mul, ite_self]

/-- `z^k D^k g`, as the mixed order `r = m ≥ k`. -/
theorem weighted_eq (g : Series) {k : ℕ} (h : k ≤ m) :
    I4Base.weighted m k g = PowerSeries.X ^ k * PowerSeries.derivative^[k] g := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [I4Base.weighted, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, I4Base.mix,
    min_eq_right h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, falling_eq]
  by_cases le : k ≤ n
  · rw [ite_eq_left le, PowerSeries.coeff_iterate_derivative,
      ← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel le]
  · rw [ite_eq_right le, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

/-- Division of a value by `α^k`. -/
theorem divideValue {g : Series} {k : ℕ} {u : F} (nz : α ≠ 0)
    (h : HasSum (placeTerm φ (φ α) (PowerSeries.X ^ k * g)) u) :
    HasSum (placeTerm φ (φ α) g) (φ (α ^ k)⁻¹ * u) := by
  have s := (hasSum_nat_add_iff' k).mpr h
  have zero : ∑ i ∈ range k, placeTerm φ (φ α) (PowerSeries.X ^ k * g) i = 0 :=
    sum_eq_zero fun i hi => by
      simp [placeTerm, PowerSeries.coeff_X_pow_mul', not_le.mpr (mem_range.mp hi)]
  rw [zero, sub_zero] at s
  have same : placeTerm φ (φ α) g = fun n =>
      φ (α ^ k)⁻¹ * placeTerm φ (φ α) (PowerSeries.X ^ k * g) (n + k) := by
    funext n
    have ne : φ α ^ k ≠ 0 := pow_ne_zero _ ((map_ne_zero φ).mpr nz)
    rw [placeTerm, placeTerm, PowerSeries.coeff_X_pow_mul, pow_add, map_inv₀, map_pow]
    field_simp
  rw [same]
  exact s.mul_left _

/-- The values of the ordinary derivatives are obtained from those of the normalized Euler
derivatives by an invertible polynomial substitution over `K`. -/
theorem ordinaryValues (g : J → Series) (u : J × Fin m → Series) (c : J × Fin m → K)
    (cn : ∀ i, c i ≠ 0) (eul : ∀ i, euler i.2.val (g i.1) = c i • u i) {y : J × Fin m → F}
    (hy : ∀ i, HasSum (placeTerm φ (φ α) (u i)) (y i)) (nz : α ≠ 0) :
    letI := φ.toAlgebra
    ∃ (e : MvPolynomial (J × Fin m) K ≃ₐ[K] MvPolynomial (J × Fin m) K) (z : J × Fin m → F),
      (∀ i, HasSum (placeTerm φ (φ α) (PowerSeries.derivative^[i.2.val] (g i.1))) (z i)) ∧
      (aeval y : MvPolynomial (J × Fin m) K →ₐ[K] F).comp e.toAlgHom = aeval z := by
  let _ := φ.toAlgebra
  let A := JetTransport.stepEquiv (fun _ : J × Fin m => 0) id c (fun _ => 0) cn
  have first := stepValues (φ := φ) (fun _ : J × Fin m => 0) id c (fun _ => 0) cn (y := y)
    (z := fun i => φ (c i) * y i) (fun i => by simp)
  have hy' (i : J × Fin m) :
      HasSum (placeTerm φ (φ α) (euler i.2.val (g i.1))) (φ (c i) * y i) := by
    have same : placeTerm φ (φ α) (euler i.2.val (g i.1)) = fun n =>
        φ (c i) * placeTerm φ (φ α) (u i) n := by
      funext n
      rw [eul]
      simp only [placeTerm, map_smul, smul_eq_mul, map_mul, mul_assoc]
    rw [same]
    exact (hy i).mul_left _
  obtain ⟨e, w, vals, ev⟩ := weightedValues g hy' m
  let a (i : J × Fin m) : K := (α ^ i.2.val)⁻¹
  have an (i : J × Fin m) : a i ≠ 0 := inv_ne_zero (pow_ne_zero _ nz)
  let B := JetTransport.stepEquiv (fun _ : J × Fin m => 0) id a (fun _ => 0) an
  have last := stepValues (φ := φ) (fun _ : J × Fin m => 0) id a (fun _ => 0) an (y := w)
    (z := fun i => φ (a i) * w i) (fun i => by simp)
  refine ⟨(B.trans e).trans A, fun i => φ (a i) * w i, fun i => ?_, ?_⟩
  · have h := vals i
    rw [weighted_eq (g i.1) i.2.isLt.le] at h
    exact divideValue nz h
  · change (aeval y).comp (A.toAlgHom.comp (e.toAlgHom.comp B.toAlgHom)) = _
    rw [← AlgHom.comp_assoc, first, ← AlgHom.comp_assoc, ev, last]

end Change

section Rectangle
open I4Base.SeedBox
variable {E : Type} [Field E] [NumberField E] {S : Alphabet} {f : Series} {α : K}

theorem equation_of_iota (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = PowerSeries.X) : SeedBox.Equation (S := S) none f :=
  ⟨zero, by
    rw [show basisSeed none = (PowerSeries.X : Series) from impulseSeed]
    exact sub_eq_iff_eq_add.mp eq⟩

section General
variable {F : Type} [NormedField F] [CompleteSpace F] {φ : K →+* F} {h : Option Label}

/-- The dilates of a seed and of its Euler derivatives have values in `K` at `φ α`. -/
theorem seedValues (hs : PrimeSet S) (h : Option Label) (N : S → ℕ) (m : ℕ) (lt : ‖φ α‖ < 1) :
    ∃ b : Grid N × Fin m → K, ∀ i, HasSum (placeTerm φ (φ α) (rhs h N m i)) (φ (b i)) := by
  have one (i : Grid N × Fin m) : ∃ b : K, HasSum (placeTerm φ (φ α) (rhs h N m i)) (φ b) := by
    have allowed := rhsAllowed hs (eulerLabel i.2.val h) i.1.val
    have sol : SolutionOn S (rhs h N m i) :=
      ⟨hs, allowed.1, 1, one_ne_zero, by rw [opOne]; exact allowed⟩
    have conv := I4Descenso.Specialization.converges φ sol (φ α) lt
    obtain ⟨b, hb⟩ := I4Descenso.Specialization.regularAt φ
      (rhsRational hs (eulerLabel i.2.val h) i.1.val) conv.of_norm.hasSum conv
    exact ⟨b, I4Descenso.Specialization.regularSum φ hb conv.of_norm.hasSum conv ▸
      conv.of_norm.hasSum⟩
  choose b hb using one
  exact ⟨b, hb⟩

/-- The proof of Corollary `rectangle` for Euler derivatives. `spec` is the specialization theorem
(rank and ideal) for the entries on the boundary; `b i` are the values of the right-hand sides. -/
theorem euler_of_specialization (hs : PrimeSet S) (sn : S.Nonempty)
    (eq : SeedBox.Equation (S := S) h f) (N : S → ℕ) (m : ℕ) (lt : ‖φ α‖ < 1)
    (b : Grid N × Fin m → K) (hb : ∀ i, HasSum (placeTerm φ (φ α) (rhs h N m i)) (φ (b i)))
    (spec : I4Descenso.Specialization.RankAndIdeal φ (jets N f m ∘ rimInclusion) α
      (values51 φ α (jets N f m ∘ rimInclusion))) :
    letI := φ.toAlgebra
    let y : Grid N × Fin m → F := values51 φ α (jets N f m)
    (∀ i, Absolute φ (φ α) (jets N f m i) (y i)) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * m : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K]
          F).toRingHom =
        Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a) (j : Fin m),
          P = X (a, j) - (C (b (a, j)) +
            ∑ p : S, C ((p.val : K) ^ j.val) * X (advance a d p, j))} := by
  let _ := φ.toAlgebra
  intro y
  have abs : ∀ i, Absolute φ (φ α) (jets N f m i) (y i) :=
    Places.absolute hs (jetSolutions hs eq) φ lt
  -- the equations at the inner indices
  have rows : ∀ (a : Grid N) (d : ¬ Outer a) (j : Fin m), y (a, j) =
      φ (b (a, j)) + ∑ p, φ (jetWeight S j.val p) * y (advance a d p, j) := by
    intro a d j
    have right := (hb (a, j)).add
      (I4Descenso.Specialization.linearSum φ (fun p => (abs (advance a d p, j)).1) (jetWeight S j.val))
    have vv : HasSum (placeTerm φ (φ α) (jets N f m (a, j))) (y (a, j)) := (abs (a, j)).1
    rw [jetRecurrence hs eq a d j] at vv
    apply vv.unique
    convert right using 1
    funext n
    simp only [placeTerm, I4Descenso.Specialization.term, rhs, map_add, add_mul]
  -- independence on the boundary
  have ai : AlgebraicIndependent K (y ∘ rimInclusion) := by
    have li : LinearIndependent K (cl ∘ (jets N f m ∘ rimInclusion)) :=
      boundaryClasses hs sn eq N m
    have ker := spec.2
    rw [Powers.span_generators_eq_bot α li] at ker
    exact algebraicIndependent_iff_ker_eq_bot.mpr ker
  exact ⟨abs, ai, eliminateJetRows (fun j => jetWeight S j.val) b y
    rows ai⟩

/-- The proof of Corollary `rectangle`: translates, and their ordinary derivatives. `spec` is the
specialization theorem for the entries on the boundary; `c a` are the values of `V_{s(a)} Θ`. -/
theorem rectangle_of_specialization (hs : PrimeSet S) (sn : S.Nonempty)
    (eq : SeedBox.Equation (S := S) h f) (N : S → ℕ) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (c : Grid N → K)
    (hc : ∀ a, HasSum (placeTerm φ (φ α) (V (index S a.val) (basisSeed h))) (φ (c a)))
    (spec : ∀ m, I4Descenso.Specialization.RankAndIdeal φ (jets N f m ∘ rimInclusion) α
      (values51 φ α (jets N f m ∘ rimInclusion))) :
    letI := φ.toAlgebra
    (let y : Grid N → F :=
        values51 φ α fun a => V (index S a.val) f
     (∀ a, Absolute φ (φ α) (V (index S a.val) f) (y a)) ∧
     AlgebraicIndependent K (fun a : Rim N => y a.val) ∧
     IntermediateField.adjoin K (Set.range y) =
       IntermediateField.adjoin K (Set.range fun a : Rim N => y a.val) ∧
     Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
       (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
     RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K]
         F).toRingHom =
       Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a),
         P = X a - (C (c a) + ∑ p : S, X (advance a d p))}) ∧
    ∀ l : ℕ,
      let y : Grid N × Fin (l + 1) → F :=
        values51 φ α fun i => PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)
      (∀ i, HasSum (placeTerm φ (φ α) (PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)))
        (y i)) ∧
      AlgebraicIndependent K (fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * (l + 1) : ℕ) : Cardinal) := by
  let _ := φ.toAlgebra
  refine ⟨?_, fun l => ?_⟩
  · -- the orders `Fin 1` are removed by the bijection `a ↦ (a, 0)`
    intro y
    have hb (i : Grid N × Fin 1) : HasSum (placeTerm φ (φ α) (rhs h N 1 i)) (φ (c i.1)) := by
      have j0 : i.2.val = 0 := by omega
      have label : eulerLabel 0 h = h := by cases h <;> rfl
      rw [rhs, j0, label]
      exact hc i.1
    obtain ⟨abs, ai, fields, rank, ideal⟩ := euler_of_specialization hs sn eq N 1 lt
      (fun i => c i.1) hb (spec 1)
    let t : Grid N ≃ Grid N × Fin 1 := (Equiv.prodUnique (Grid N) (Fin 1)).symm
    let r : Rim N ≃ Rim N × Fin 1 := (Equiv.prodUnique (Rim N) (Fin 1)).symm
    have jet (i : Grid N × Fin 1) : jets N f 1 i = V (index S i.1.val) f := zeroOrderJets i
    have read : y = values51 φ α (jets N f 1) ∘ t := by
      funext a
      change ∑' n, _ = ∑' n, _
      rw [jet]
      rfl
    have rim : (fun a : Rim N => y a.val) =
        (values51 φ α (jets N f 1) ∘ rimInclusion) ∘ r := by rw [read]; rfl
    refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
    · have := abs (t a)
      rw [jet] at this
      rw [read]
      exact this
    · rw [rim]
      exact ai.comp r r.injective
    · rw [rim, read, t.surjective.range_comp, r.surjective.range_comp]
      exact fields
    · rw [read, t.surjective.range_comp, rank, mul_one]
    · let T := renameEquiv K t
      have comp : (aeval y : MvPolynomial (Grid N) K →ₐ[K] _) =
          (aeval (values51 φ α (jets N f 1))).comp T.toAlgHom := by
        apply algHom_ext
        intro a
        rw [read]
        simp [T]
      have ker : RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K]
          F).toRingHom =
          Ideal.comap T.toRingEquiv (RingHom.ker (aeval (values51 φ α (jets N f 1)) :
            MvPolynomial (Grid N × Fin 1) K →ₐ[K] F).toRingHom) := by
        rw [comp]
        rfl
      rw [ker, ideal, ← Ideal.map_symm, Ideal.map_span]
      congr 1
      have back (a : Grid N) (j : Fin 1) : T.toRingEquiv.symm (X (a, j)) = X a := by
        change rename t.symm (X (a, j)) = _
        rw [rename_X]
        rfl
      have const (k : K) : T.toRingEquiv.symm (C k) = C k := by
        change rename t.symm (C k) = _
        rw [rename_C]
      ext P
      constructor
      · rintro ⟨_, ⟨a, d, j, rfl⟩, rfl⟩
        refine ⟨a, d, ?_⟩
        have j0 : j.val = 0 := by omega
        simp only [j0, pow_zero, map_one, one_mul]
        rw [map_sub, map_add, map_sum, back, const]
        simp only [back]
      · rintro ⟨a, d, rfl⟩
        refine ⟨_, ⟨a, d, 0, rfl⟩, ?_⟩
        simp only [Fin.val_zero, pow_zero, map_one, one_mul]
        rw [map_sub, map_add, map_sum, back, const]
        simp only [back]
  · intro y
    obtain ⟨b, hb⟩ := seedValues hs h N (l + 1) lt
    obtain ⟨abs, ai, fields, rank, -⟩ := euler_of_specialization hs sn eq N (l + 1) lt b hb
      (spec (l + 1))
    let w (i : Grid N × Fin (l + 1)) : K := (index S i.1.val : K) ^ i.2.val
    have wn (i : Grid N × Fin (l + 1)) : w i ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs i.1.val).ne')
    have eul (i : Grid N × Fin (l + 1)) :
        euler i.2.val (V (index S i.1.val) f) = w i • jets N f (l + 1) i := eulerDilate _ _ _
    obtain ⟨e, z, hz, ez⟩ := ordinaryValues (fun a : Grid N => V (index S a.val) f)
      (jets N f (l + 1)) w wn eul (fun i => (abs i).1) nz
    obtain ⟨e', z', hz', ez'⟩ := ordinaryValues (fun a : Rim N => V (index S a.val.val) f)
      (jets N f (l + 1) ∘ rimInclusion) (w ∘ rimInclusion) (fun i => wn (rimInclusion i))
      (fun i => eul (rimInclusion i)) (fun i => (abs (rimInclusion i)).1) nz
    have yz : y = z := funext fun i => (hz i).tsum_eq
    have yz' : (fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) = z' :=
      funext fun i => (hz' i).tsum_eq
    have full := fieldsOfChange (φ := φ) e ez
    have part := fieldsOfChange (φ := φ) e' ez'
    rw [yz', yz]
    refine ⟨hz, ?_, full.trans (fields.trans part.symm), by rw [full, rank]⟩
    apply algebraicIndependent_iff_injective_aeval.mpr
    rw [← ez']
    exact (algebraicIndependent_iff_injective_aeval.mp ai).comp e'.injective

omit [CompleteSpace F] in
/-- The value of `V_s ι` is `α ^ s`. -/
theorem iotaValue {s : ℕ} (pos : 0 < s) :
    HasSum (placeTerm φ (φ α) (V s (basisSeed none))) (φ (α ^ s)) := by
  have h := I4Descenso.Specialization.polynomialSum φ (Polynomial.X ^ s) α
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← VX pos.ne'] at h
  rw [show basisSeed none = (PowerSeries.X : Series) from impulseSeed]
  exact h

end General

theorem equation_of_seed {h : Option Label} (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = basisSeed h) : SeedBox.Equation (S := S) h f :=
  ⟨zero, sub_eq_iff_eq_add.mp eq⟩

/-- **Corollary `rectangle`, seed `ι`, Euler derivatives, at every contracting place**, from (b). See
`rectangle_iota_euler`. -/
theorem rectangle_iota_eulerOfRealQ (mat : I4Base.AllPrimeLogs) (hs : PrimeSet S)
    (sn : S.Nonempty) (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = PowerSeries.X) (N : S → ℕ) (m : ℕ) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    let y : Grid N × Fin m → I4Descenso.evaluationField v := values51 φ α (jets N f m)
    (∀ i, Absolute φ (φ α) (jets N f m i) (y i)) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * m : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K]
          I4Descenso.evaluationField v).toRingHom =
        Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a) (j : Fin m),
          P = X (a, j) - (C (α ^ index S a.val) +
            ∑ p : S, C ((p.val : K) ^ j.val) * X (advance a d p, j))} :=
  euler_of_specialization hs sn (equation_of_iota zero eq) N m lt (fun i => α ^ index S i.1.val)
    (fun i => iotaValue (indexPos hs i.1.val)) (SparsePlace.placeOfRealQ mat hs
      (fun i => jetPolynomial hs (equation_of_iota zero eq) (rimInclusion i)) v φ nz lt)

/-- **Corollary `rectangle`, seed `ι`, at every contracting place**, from (b). See
`rectangle_iota`. -/
theorem rectangle_iotaOfRealQ (mat : I4Base.AllPrimeLogs) (hs : PrimeSet S)
    (sn : S.Nonempty) (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = PowerSeries.X) (N : S → ℕ) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    (let y : Grid N → I4Descenso.evaluationField v :=
        values51 φ α fun a => V (index S a.val) f
     (∀ a, Absolute φ (φ α) (V (index S a.val) f) (y a)) ∧
     AlgebraicIndependent K (fun a : Rim N => y a.val) ∧
     IntermediateField.adjoin K (Set.range y) =
       IntermediateField.adjoin K (Set.range fun a : Rim N => y a.val) ∧
     Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
       (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
     RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K]
         I4Descenso.evaluationField v).toRingHom =
       Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a),
         P = X a - (C (α ^ index S a.val) + ∑ p : S, X (advance a d p))}) ∧
    ∀ l : ℕ,
      let y : Grid N × Fin (l + 1) → I4Descenso.evaluationField v :=
        values51 φ α fun i => PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)
      (∀ i, HasSum (placeTerm φ (φ α) (PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)))
        (y i)) ∧
      AlgebraicIndependent K (fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * (l + 1) : ℕ) : Cardinal) :=
  rectangle_of_specialization hs sn (equation_of_iota zero eq) N nz lt
    (fun a => α ^ index S a.val) (fun a => iotaValue (indexPos hs a.val)) fun _ =>
      SparsePlace.placeOfRealQ mat hs
        (fun i => jetPolynomial hs (equation_of_iota zero eq) (rimInclusion i)) v φ nz lt

/-- **Corollary `rectangle`, seed `ι`, Euler derivatives, at every contracting place.** Let `S` (the
printed `T`) be a nonempty finite set of primes, `f(0) = 0` and `f - ∑_{p ∈ S} V_p f = z`. The series
`jets N f m (a, j)` is `V_{s(a)} (θ^j f)`, for `a` in the box `0 ≤ a_p < N_p` and `j < m`. At every place
with `0 < ‖φ α‖ < 1` their values with some `a_p = N_p - 1` (`Rim N`) are algebraically independent and
generate the field of all the values, the transcendence degree is `(∏ N_p - ∏ (N_p - 1)) m`, and the
equations at the other indices generate the ideal of relations. -/
theorem rectangle_iota_euler [ExternalInput.Logarithms] (hs : PrimeSet S)
    (sn : S.Nonempty) (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = PowerSeries.X) (N : S → ℕ) (m : ℕ) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    let y : Grid N × Fin m → I4Descenso.evaluationField v := values51 φ α (jets N f m)
    (∀ i, Absolute φ (φ α) (jets N f m i) (y i)) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * m : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K]
          I4Descenso.evaluationField v).toRingHom =
        Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a) (j : Fin m),
          P = X (a, j) - (C (α ^ index S a.val) +
            ∑ p : S, C ((p.val : K) ^ j.val) * X (advance a d p, j))} :=
  rectangle_iota_eulerOfRealQ Port103.realQ hs sn zero eq N m v φ nz lt

/-- **Corollary `rectangle`, seed `ι`, at every contracting place.** Let `S` (the printed `T`) be a
nonempty finite set of primes, `f(0) = 0` and `f - ∑_{p ∈ S} V_p f = z`; the box is `0 ≤ a_p < N_p`. At
every place with `0 < ‖φ α‖ < 1`:
* the values of the translates `V_{s(a)} f` with some `a_p = N_p - 1` (`Rim N`) are algebraically
  independent and generate the field of all the values, the transcendence degree is
  `∏ N_p - ∏ (N_p - 1)`, and the equations at the other indices generate the ideal of relations;
* with the ordinary derivatives of the translates through order `l` the degree is multiplied by `l + 1`,
  and the entries over the same boundary still form a basis. The value of a derivative at the place is
  the sum of the formally derived series. -/
theorem rectangle_iota [ExternalInput.Logarithms] (hs : PrimeSet S)
    (sn : S.Nonempty) (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = PowerSeries.X) (N : S → ℕ) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    (let y : Grid N → I4Descenso.evaluationField v :=
        values51 φ α fun a => V (index S a.val) f
     (∀ a, Absolute φ (φ α) (V (index S a.val) f) (y a)) ∧
     AlgebraicIndependent K (fun a : Rim N => y a.val) ∧
     IntermediateField.adjoin K (Set.range y) =
       IntermediateField.adjoin K (Set.range fun a : Rim N => y a.val) ∧
     Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
       (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
     RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K]
         I4Descenso.evaluationField v).toRingHom =
       Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a),
         P = X a - (C (α ^ index S a.val) + ∑ p : S, X (advance a d p))}) ∧
    ∀ l : ℕ,
      let y : Grid N × Fin (l + 1) → I4Descenso.evaluationField v :=
        values51 φ α fun i => PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)
      (∀ i, HasSum (placeTerm φ (φ α) (PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)))
        (y i)) ∧
      AlgebraicIndependent K (fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * (l + 1) : ℕ) : Cardinal) :=
  rectangle_iotaOfRealQ Port103.realQ hs sn zero eq N v φ nz lt

/-- **Corollary `rectangle`, at most two primes and any seed, at every contracting place.** Let `S`
(the printed `T`) consist of one or two primes, let `Θ` be a seed (`none` is `ι`), `f(0) = 0` and
`f - ∑_{p ∈ S} V_p f = Θ`; the box is `0 ≤ a_p < N_p`. The conclusions are those of
`rectangle_iota`; the constant of the equation at `a` is the value of `V_{s(a)} Θ`. No external
input. Nothing is assumed about the conductor of `Θ`. -/
theorem rectangle_small (hs : PrimeSet S)
    (sn : S.Nonempty) (size : S.card ≤ 2) (Θ : Option Label) (zero : PowerSeries.constantCoeff f = 0)
    (eq : f - ∑ p : S, V p.val f = basisSeed Θ) (N : S → ℕ) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    (let y : Grid N → I4Descenso.evaluationField v :=
        values51 φ α fun a => V (index S a.val) f
     (∀ a, Absolute φ (φ α) (V (index S a.val) f) (y a)) ∧
     AlgebraicIndependent K (fun a : Rim N => y a.val) ∧
     IntermediateField.adjoin K (Set.range y) =
       IntermediateField.adjoin K (Set.range fun a : Rim N => y a.val) ∧
     Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
       (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
     ∃ c : Grid N → K,
       (∀ a, HasSum (placeTerm φ (φ α) (V (index S a.val) (basisSeed Θ))) (φ (c a))) ∧
       RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K]
           I4Descenso.evaluationField v).toRingHom =
         Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a),
           P = X a - (C (c a) + ∑ p : S, X (advance a d p))}) ∧
    ∀ l : ℕ,
      let y : Grid N × Fin (l + 1) → I4Descenso.evaluationField v :=
        values51 φ α fun i => PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)
      (∀ i, HasSum (placeTerm φ (φ α) (PowerSeries.derivative^[i.2.val] (V (index S i.1.val) f)))
        (y i)) ∧
      AlgebraicIndependent K (fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      IntermediateField.adjoin K (Set.range y) =
        IntermediateField.adjoin K (Set.range fun i : Rim N × Fin (l + 1) => y (i.1.val, i.2)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((((∏ p, N p) - ∏ p, (N p - 1)) * (l + 1) : ℕ) : Cardinal) := by
  have seed := equation_of_seed zero eq
  obtain ⟨b, hb⟩ := seedValues (φ := φ) hs Θ N 1 lt
  have hc (a : Grid N) :
      HasSum (placeTerm φ (φ α) (V (index S a.val) (basisSeed Θ))) (φ (b (a, 0))) := by
    have label : eulerLabel 0 Θ = Θ := by cases Θ <;> rfl
    have h := hb (a, 0)
    rw [rhs, Fin.val_zero, label] at h
    exact h
  obtain ⟨⟨abs, ai, fields, rank, ideal⟩, derivatives⟩ :=
    rectangle_of_specialization hs sn seed N nz lt (fun a => b (a, 0)) hc fun _ =>
      (Run102.firstAtPlace hs size (fun i => jetSolutions hs seed (rimInclusion i)) v φ nz lt).1.1
  exact ⟨⟨abs, ai, fields, rank, _, hc, ideal⟩, derivatives⟩

end Rectangle

end CandidateI.PlaceCompositions
