import CandidateI.Values.OneBase
import CandidateI.Opening.PascalPlaces
import CandidateI.Opening.Divisors
import CandidateI.Printed.JetValues
import CandidateI.Places
import CandidateI.Trace.Ordinary
import CandidateI.RotDiff
import CandidateI.Directions
import CandidateI.Thin.ConsExample
import CandidateI.Orbits.Independence
import CandidateI.PrincipalNotation

/-!
# Article I, Section 16: the example after Remark 16.6

"Let `L(0) = 0` and `L - V_2 L - V_3 L = z/(1 - z)`. For each fixed integer `b ≥ 2` and each nonzero algebraic `α`, the numbers `G^{(k)}(α^{b^j})`, `L^{(k)}(α^{b^j})` (`j, k ∈ ℕ`) are jointly
algebraically independent over `K` at any prescribed contracting place."

`orbit_derivatives` is this statement. As in the article, both symbols have denominator `1 - X_2 - X_3`; the Euler derivatives of each family are independent by Proposition 16.5
(`family_independent`); the two families use different seeds (`separate`); the values follow from the theorem for two exponent directions, here Theorem A(1) at a place in the place of Theorem 8.1;
and the ordinary derivatives are a triangular change of the Euler derivatives (`value_derivative`).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open I4Descenso (Place evaluationField)
open CandidateI CandidateI.Orbits.Independence CandidateI.Values CandidateI.RotDiff
open CandidateI.Printed
open CandidateI.Printed.FirstPowers (stirling stirling_self term_ordinary ordinary_summable)
open scoped Classical

namespace CandidateI.Text.OrbitDerivatives
noncomputable section

variable {S : Alphabet}

/-! ### Lists on disjoint sets of seeds -/

/-- A row extended by zero to a larger set of seeds. -/
def extend (Λ Λ' : Labels) (B : Λ → RowRing S) : Λ' → RowRing S := fun j => if h : j.val ∈ Λ then B ⟨j.val, h⟩ else 0

theorem action_extend (hS : PrimeSet S) {Λ Λ' : Labels} (sub : Λ ⊆ Λ') (B : Λ → RowRing S) : action hS (extend Λ Λ' B) = action hS B := by
  let F : Option Label → Series := fun x => if h : x ∈ Λ then operateRow hS (B ⟨x, h⟩) (basisSeed x) else 0
  have left : action hS (extend Λ Λ' B) = ∑ x ∈ Λ', F x := by
    rw [action, ← Finset.sum_coe_sort Λ' F]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ∈ Λ
    · simp only [F, extend, h, dite_true]
    · simp only [F, extend, h, dite_false]
      exact (ArticleI.Manuscript.operatorSeries hS (basisSeed j.val)).map_zero
  have right : action hS B = ∑ x ∈ Λ, F x := by
    rw [action, ← Finset.sum_coe_sort Λ F]
    exact Finset.sum_congr rfl fun j _ => by simp only [F, j.2, dite_true]
  rw [left, right]
  exact (Finset.sum_subset sub fun x _ hx => by simp only [F, hx, dite_false]).symm

/-- If the sum of a combination of one list and a combination of another is a rational function, and the two lists have no seed in common, then each combination is a rational function. -/
theorem separate (hS : PrimeSet S) {I J : Type} [Fintype I] [Fintype J] {Λ Λ' : Labels} (disj : Disjoint Λ Λ') (B : I → Λ → RowRing S)
    (reg : ∀ i l, RegularOperator S (B i l)) (B' : J → Λ' → RowRing S) (reg' : ∀ i l, RegularOperator S (B' i l)) (c : I → K) (c' : J → K)
    (h : ∑ i, c i • action hS (B i) + ∑ j, c' j • action hS (B' j) ∈ rational) : ∑ i, c i • action hS (B i) ∈ rational := by
  have zero : RegularOperator S (0 : RowRing S) := ⟨0, 1, by simp, by simp⟩
  let C : I ⊕ J → (Λ ∪ Λ' : Labels) → RowRing S := Sum.elim (fun i => extend Λ _ (B i)) fun j => extend Λ' _ (B' j)
  have regC (s : I ⊕ J) (l : (Λ ∪ Λ' : Labels)) : RegularOperator S (C s l) := by
    rcases s with i | j
    · by_cases m : l.val ∈ Λ
      · simpa only [C, Sum.elim_inl, extend, m, dite_true] using reg i ⟨l.val, m⟩
      · simpa only [C, Sum.elim_inl, extend, m, dite_false] using zero
    · by_cases m : l.val ∈ Λ'
      · simpa only [C, Sum.elim_inr, extend, m, dite_true] using reg' j ⟨l.val, m⟩
      · simpa only [C, Sum.elim_inr, extend, m, dite_false] using zero
  have left (i : I) : action hS (C (Sum.inl i)) = action hS (B i) := action_extend hS Finset.subset_union_left (B i)
  have right (j : J) : action hS (C (Sum.inr j)) = action hS (B' j) := action_extend hS Finset.subset_union_right (B' j)
  have crit := (actionCriterion hS C regC (Sum.elim c c')).mp (by
    rw [Fintype.sum_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, left, right] using h)
  refine (actionCriterion hS B reg c).mpr fun l => ?_
  have e := crit ⟨l.val, Finset.mem_union_left _ l.2⟩
  have out : l.val ∉ Λ' := Finset.disjoint_left.mp disj l.2
  rw [Fintype.sum_sum_type] at e
  simpa only [C, Sum.elim_inl, Sum.elim_inr, extend, l.2, out, dite_true, dite_false, smul_zero, Finset.sum_const_zero, add_zero] using e

/-! ### One family -/

/-- The common denominator `1 - X_p - X_q`. -/
def den (p q : S) : MvPolynomial S K := 1 - X p - X q

theorem den_unit (p q : S) : constantCoeff (den p q) = 1 := by simp [den]

theorem den_ne (p q : S) : den p q ≠ 0 := fun h => by
  have e := den_unit p q
  rw [h, map_zero] at e
  exact zero_ne_one e

theorem den_inv (p q : S) : (den p q : RowRing S) * (den p q : RowRing S)⁻¹ = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq, den_unit]
  exact one_ne_zero

/-- The symbol `1/(1 - X_p - X_q)` at the seed `Θ`. -/
def sym (p q : S) (Θ : Option Label) : (({Θ} : Labels) : Type) → RowRing S := fun _ => (den p q : RowRing S)⁻¹

theorem sym_eq (p q : S) (Θ : Option Label) (l) : (den p q : RowRing S) * sym p q Θ l = (1 : MvPolynomial S K) := by
  rw [sym, den_inv, MvPolynomial.coe_one]

/-- The solution of `F - V_p F - V_q F = Θ` with `F(0) = 0` has this symbol. -/
theorem solution_action (hS : PrimeSet S) (p q : S) (Θ : Option Label) {F : Series} (zero : PowerSeries.constantCoeff F = 0)
    (eq : applyOp S (den p q) F = basisSeed Θ) : action hS (sym p q Θ) = F := by
  have one : action hS (sym p q Θ) = operateRow hS (den p q : RowRing S)⁻¹ (basisSeed Θ) :=
    (Finset.sum_coe_sort ({Θ} : Labels) fun j => operateRow hS (den p q : RowRing S)⁻¹ (basisSeed j)).trans (Finset.sum_singleton _ _)
  rw [one]
  exact operateRow_from_inverse hS (den p q) _ (by rw [mul_comm]; exact den_inv p q) zero eq

/-- The dilates `V_{b^j} θ^k F` of the Euler derivatives of one series `F` with symbol `1/(1 - X_p - X_q)` at `Θ`, for distinct pairs `(j, k)`: no nontrivial combination is a rational function. -/
theorem family_independent (hS : PrimeSet S) {p q : S} (ne : p ≠ q) (Θ : Option Label) {b : ℕ} (hb : 2 ≤ b) (sub : b.primeFactors ⊆ S) {I : Type} [Fintype I] (j k : I → ℕ)
    (inj : Function.Injective fun i => (j i, k i)) :
    ∃ C : I → transformedLabels {Θ} k → RowRing S, (∀ i l, RegularOperator S (C i l)) ∧
      (∀ i, action hS (C i) = V (b ^ j i) (euler (k i) (action hS (sym p q Θ)))) ∧
      ∀ c : I → K, ∑ i, c i • action hS (C i) ∈ rational → c = 0 := by
  obtain ⟨g, hg⟩ := indexCovers hS (by omega) sub
  have reg := regular_orbitSymbol (sym p q Θ) (fun l => ⟨1, den p q, den_unit p q, sym_eq p q Θ l⟩) (fun i => j i • g) k
  refine ⟨orbitSymbol (sym p q Θ) (fun i => j i • g) k, reg, fun i => ?_, fun c h => ?_⟩
  · rw [action_orbitSymbol, index_nsmul, hg]
  · refine symbols_independent hS (sym p q Θ) (fun _ => den p q) (fun _ => 1) (sym_eq p q Θ) (fun _ => isRelPrime_one_right) (Δ := den p q)
      (fun C => ⟨fun h => h ⟨Θ, Finset.mem_singleton_self Θ⟩, fun h _ => h⟩) (by rw [den_unit]; exact one_ne_zero) (Submodule.span ℚ {Width.vec g}) ?_ (fun i => j i • g) k ?_ ?_ c
      ((actionCriterion hS _ reg c).mp h)
    · intro all
      have le : Submodule.span ℚ (Width.vec '' ((den p q).support : Set (Expn S))) ≤ Submodule.span ℚ {Width.vec g} := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, rfl⟩
        exact all a ha
      have two := support_plane ne
      have one := (Submodule.finrank_mono le).trans (finrank_span_le_card ({Width.vec g} : Set (S → ℚ)))
      rw [den, two] at one
      simp at one
    · intro i i' h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine inj (Prod.ext ?_ h2)
      have e := congrArg (index S) h1
      rw [index_nsmul, index_nsmul, hg] at e
      exact Nat.pow_right_injective hb e
    · intro i
      refine Submodule.mem_span_singleton.mpr ⟨(j i : ℚ), ?_⟩
      funext x
      simp [Width.vec]

/-! ### Ordinary derivatives at a point -/

/-- `w^k F^{(k)}(w) = ∑_{i ≤ k} s(k, i) (θ^i F)(w)`. -/
theorem value_derivative {F : Type} [NormedField F] (φ : K →+* F) {w : F} {g : Series} {x : ℕ → F} (conv : ∀ i, HasSum (placeTerm φ w (euler i g)) (x i)) (k : ℕ) :
    w ^ k * ∑' r, placeTerm φ w (FirstPowers.ordinary k g) r = ∑ i ∈ range (k + 1), φ (stirling k i) * x i := by
  have total : HasSum (placeTerm φ w ((PowerSeries.X : Series) ^ k * FirstPowers.ordinary k g)) (∑ i ∈ range (k + 1), φ (stirling k i) * x i) := by
    have h := hasSum_sum (s := range (k + 1)) fun i _ => (conv i).mul_left (φ (stirling k i))
    have e : placeTerm φ w ((PowerSeries.X : Series) ^ k * FirstPowers.ordinary k g) = fun r => ∑ i ∈ range (k + 1), φ (stirling k i) * placeTerm φ w (euler i g) r :=
      funext fun r => term_ordinary φ _ k g r
    rw [e]
    exact h
  have low : ∀ r ∈ range k, placeTerm φ w ((PowerSeries.X : Series) ^ k * FirstPowers.ordinary k g) r = 0 := by
    intro r hr
    rw [placeTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hr)), map_zero, zero_mul]
  rw [← total.tsum_eq, ← total.summable.sum_add_tsum_nat_add k, Finset.sum_eq_zero low, zero_add, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [placeTerm, PowerSeries.coeff_X_pow_mul]
  ring

/-- At points `a_j ≠ 0`, the values of the ordinary derivatives of the series `F_s` are algebraically independent if those of the Euler derivatives are. -/
theorem ordinary_values {N : Type} [NormedField N] [CompleteSpace N] (φ : K →+* N) (F : Fin 2 → Series) {a : ℕ → K} (a0 : ∀ j, a j ≠ 0) {e : (Fin 2 × ℕ) × ℕ → N}
    (conv : ∀ s j k, Absolute φ (φ (a j)) (euler k (F s)) (e ((s, j), k))) (ind : let _ := φ.toAlgebra; AlgebraicIndependent K e) :
    let _ := φ.toAlgebra
    let y : (Fin 2 × ℕ) × ℕ → N := fun u => ∑' n, placeTerm φ (φ (a u.1.2)) (FirstPowers.ordinary u.2 (F u.1.1)) n
    (∀ s j k, Absolute φ (φ (a j)) (FirstPowers.ordinary k (F s)) (y ((s, j), k))) ∧ AlgebraicIndependent K y := by
  intro _ y
  have nz (j : ℕ) : φ (a j) ≠ 0 := (map_ne_zero φ).mpr (a0 j)
  refine ⟨fun s j k => ?_, ?_⟩
  · have h : Summable fun r => ‖placeTerm φ (φ (a j)) (FirstPowers.ordinary k (F s)) r‖ :=
      ordinary_summable φ (nz j) (fun i => (conv s j i).2) k
    exact ⟨h.of_norm.hasSum, h⟩
  · refine CandidateI.Orbits.Criterion.triangular_family (fun u => (a u.1.2 ^ u.2)⁻¹) (fun u i => (a u.1.2 ^ u.2)⁻¹ * stirling u.2 i)
      (fun u => inv_ne_zero (pow_ne_zero _ (a0 _))) ind ?_
    rintro ⟨⟨s, j⟩, k⟩
    have rel : φ (a j) ^ k * y ((s, j), k) = ∑ i ∈ range (k + 1), φ (stirling k i) * e ((s, j), i) :=
      value_derivative φ (fun i => (conv s j i).1) k
    rw [Finset.sum_range_succ, stirling_self, map_one, one_mul] at rel
    change y ((s, j), k) = φ (a j ^ k)⁻¹ * e ((s, j), k) + ∑ i ∈ range k, φ ((a j ^ k)⁻¹ * stirling k i) * e ((s, j), i)
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (nz j))).mpr rel, mul_add, add_comm, Finset.mul_sum, map_inv₀, map_pow]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, map_inv₀, map_pow, mul_assoc]

/-! ### The two families together -/

/-- The seeds of `G` and of `L`: `z` and `z/(1 - z)`. -/
def seeds : Fin 2 → Option Label := ![none, some Thin.Cons.labelOne]

/-- The functions `V_{b^j} θ^k F_s`, for `u = ((s, j), k)`. -/
def family (b : ℕ) (F : Fin 2 → Series) (u : (Fin 2 × ℕ) × ℕ) : Series := V (b ^ u.1.2) (euler u.2 (F u.1.1))

/-- The classes of finitely many of these functions are linearly independent. -/
theorem family_classes (hS : PrimeSet S) {p q : S} (pq : p ≠ q) {b : ℕ} (hb : 2 ≤ b) (sub : b.primeFactors ⊆ S) {F : Fin 2 → Series}
    (actF : ∀ s, action hS (sym p q (seeds s)) = F s) {I : Type} [Fintype I] {r : I → (Fin 2 × ℕ) × ℕ} (inj : Function.Injective r) :
    LinearIndependent K (cl ∘ fun i => family b F (r i)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have rat : ∑ i, c i • family b F (r i) ∈ rational := by
    refine (Submodule.Quotient.mk_eq_zero rational).mp ?_
    change cl (∑ i, c i • family b F (r i)) = 0
    rw [map_sum]
    simpa only [map_smul, Function.comp_apply] using hc
  let P : I → Prop := fun i => (r i).1.1 = 0
  have zeroP (i : {i // P i}) : (r i).1.1 = 0 := i.2
  have oneP (i : {i // ¬ P i}) : (r i).1.1 = 1 := by
    have h := i.2
    change ¬ (r i).1.1 = 0 at h
    omega
  obtain ⟨C, reg, act, ind⟩ := family_independent hS pq (seeds 0) hb sub (fun i : {i // P i} => (r i).1.2) (fun i => (r i).2) fun i i' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (inj (Prod.ext (Prod.ext ((zeroP i).trans (zeroP i').symm) h1) h2))
  obtain ⟨C', reg', act', ind'⟩ := family_independent hS pq (seeds 1) hb sub (fun i : {i // ¬ P i} => (r i).1.2) (fun i => (r i).2) fun i i' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (inj (Prod.ext (Prod.ext ((oneP i).trans (oneP i').symm) h1) h2))
  have disj : Disjoint (transformedLabels {seeds 0} fun i : {i // P i} => (r i).2) (transformedLabels {seeds 1} fun i : {i // ¬ P i} => (r i).2) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    obtain ⟨i', -, h'⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨y', hy', e'⟩ := Finset.mem_image.mp h'
    rw [Finset.mem_singleton.mp hy] at e
    rw [Finset.mem_singleton.mp hy', ← e] at e'
    exact Option.some_ne_none _ e'
  have f1 (i : {i // P i}) : family b F (r i) = action hS (C i) := by
    rw [act, actF, family, zeroP]
  have f2 (i : {i // ¬ P i}) : family b F (r i) = action hS (C' i) := by
    rw [act', actF, family, oneP]
  rw [← Fintype.sum_subtype_add_sum_subtype P] at rat
  simp only [f1, f2] at rat
  have z := ind _ (separate hS disj C reg C' reg' _ _ rat)
  have z' := ind' _ (separate hS disj.symm C' reg' C reg _ _ (by rw [add_comm]; exact rat))
  intro i
  by_cases h : P i
  · exact congrFun z ⟨i, h⟩
  · exact congrFun z' ⟨i, h⟩

/-- The values `(θ^k F_s)(α^{b^j})` at a contracting place: the series converge absolutely and the values are algebraically independent. -/
theorem euler_values (hS : PrimeSet S) {p q : S} (pq : p ≠ q) {b : ℕ} (hb : 2 ≤ b) (sub : b.primeFactors ⊆ S) {F : Fin 2 → Series}
    (F0 : ∀ s, PowerSeries.constantCoeff (F s) = 0) (eqF : ∀ s, applyOp S (den p q) (F s) = basisSeed (seeds s)) {α : K} (nz : α ≠ 0)
    {E : Type} [Field E] [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let e : (Fin 2 × ℕ) × ℕ → evaluationField v := fun u => ∑' n, placeTerm φ (φ (α ^ b ^ u.1.2)) (euler u.2 (F u.1.1)) n
    (∀ u, Absolute φ (φ (α ^ b ^ u.1.2)) (euler u.2 (F u.1.1)) (e u)) ∧ AlgebraicIndependent K e := by
  intro _ e
  have bpos (j : ℕ) : 0 < b ^ j := Nat.pow_pos (by omega)
  have f0 (u : (Fin 2 × ℕ) × ℕ) : PowerSeries.constantCoeff (family b F u) = 0 := by
    rw [family, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, V, PowerSeries.coeff_mk, ite_eq_left (dvd_zero _), Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact euler_zero_coeff u.2 (F0 u.1.1)
  have allowed (u : (Fin 2 × ℕ) × ℕ) : AllowedRHS (applyOp S (eulerPolynomial S u.2 (den p q)) (family b F u)) := by
    rw [family, opCommutes hS _ (bpos u.1.2), ← euler_applyOp hS u.2 (den p q) (F0 u.1.1), eqF, eulerSeed]
    exact seedSpaceAllowed (dilateMem (bpos u.1.2) (seedMem _))
  have eulerNe (k : ℕ) : eulerPolynomial S k (den p q) ≠ 0 := fun h => by
    have e := CandidateI.Printed.FirstPowers.constant_euler k (den_unit p q)
    rw [h, map_zero] at e
    exact zero_ne_one e
  have conv (u : (Fin 2 × ℕ) × ℕ) : Absolute φ (φ (α ^ b ^ u.1.2)) (euler u.2 (F u.1.1)) (values51 φ α (fun _ : Unit => family b F u) ()) :=
    (Trace.Ordinary.absolute_V (bpos u.1.2) _).mp
      (Places.absolute hS (fun _ : Unit => ⟨hS, f0 u, eulerPolynomial S u.2 (den p q), eulerNe u.2, allowed u⟩) φ lt ())
  have val (u : (Fin 2 × ℕ) × ℕ) : e u = values51 φ α (fun _ : Unit => family b F u) () := (conv u).1.tsum_eq
  refine ⟨fun u => by rw [val]; exact conv u, ?_⟩
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have : Fintype t := ht.fintype
  have width : Module.finrank ℚ (Width.diffSpace fun i : t => eulerPolynomial S i.val.2 (den p q)) ≤ 2 := by
    have le : Width.diffSpace (fun i : t => eulerPolynomial S i.val.2 (den p q)) ≤ Submodule.span ℚ (Width.vec '' ((den p q).support : Set (Expn S))) := by
      refine iSup_le fun i => ?_
      rw [Width.diffSpan, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [CandidateI.Printed.FirstPowers.support_euler hS] at hx hy
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨y, hy, rfl⟩)
    exact (Submodule.finrank_mono le).trans (support_plane pq).le
  have rank := (A1.atPlace hS (f := fun i : t => family b F i.val) (fun i => eulerPolynomial S i.val.2 (den p q)) (fun i => eulerNe _) (fun i => f0 _) (fun i => allowed _) width v φ nz lt).1.1
  have classes : LinearIndependent K (cl ∘ fun i : t => family b F i.val) :=
    family_classes hS pq hb sub (fun s => solution_action hS p q (seeds s) (F0 s) (eqF s)) Subtype.val_injective
  have h := CandidateI.Opening.independent_of_classes rank classes
  have values : (fun i : t => e i.val) = values51 φ α fun i : t => family b F i.val := funext fun i => val i.val
  rw [values]
  exact h

/-! ### The theorem -/

/-- **Section 16, after Remark 16.6.** Let `G(0) = 0`, `G(z) = z + G(z²) + G(z³)`, and `L(0) = 0`, `L - V_2 L - V_3 L = z/(1 - z)`. Let `b ≥ 2` be an integer, `α` a nonzero algebraic number and `v` a place with
an embedding `φ` such that `|φ(α)| < 1`. The series of all derivatives `G^{(k)}`, `L^{(k)}` converge absolutely at all points `α^{b^j}`, and the numbers `G^{(k)}(α^{b^j})` and `L^{(k)}(α^{b^j})`, for all `j, k ≥ 0`, are
jointly algebraically independent over `K`. Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`. -/
theorem orbit_derivatives {G L : Series} (hG : PowerSeries.constantCoeff G = 0 ∧ G = PowerSeries.X + V 2 G + V 3 G)
    (hL : PowerSeries.constantCoeff L = 0 ∧ L - V 2 L - V 3 L = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) {b : ℕ} (hb : 2 ≤ b) {α : K} (nz : α ≠ 0)
    {E : Type} [Field E] [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let g : ℕ × ℕ → evaluationField v := fun u => ∑' n, φ (PowerSeries.coeff n (PowerSeries.derivative^[u.1] G)) * φ (α ^ b ^ u.2) ^ n
    let l : ℕ × ℕ → evaluationField v := fun u => ∑' n, φ (PowerSeries.coeff n (PowerSeries.derivative^[u.1] L)) * φ (α ^ b ^ u.2) ^ n
    (∀ k j, Absolute φ (φ (α ^ b ^ j)) (PowerSeries.derivative^[k] G) (g (k, j)) ∧ Absolute φ (φ (α ^ b ^ j)) (PowerSeries.derivative^[k] L) (l (k, j))) ∧
      AlgebraicIndependent K (Sum.elim g l) := by
  intro _ g l
  obtain ⟨S, hS, sub, p, q, hp, hq⟩ : ∃ S : Alphabet, PrimeSet S ∧ b.primeFactors ⊆ S ∧ ∃ p q : S, (p : ℕ) = 2 ∧ (q : ℕ) = 3 := by
    refine ⟨{2, 3} ∪ b.primeFactors, fun r hr => ?_, Finset.subset_union_right, ⟨2, Finset.mem_union_left _ (by simp)⟩, ⟨3, Finset.mem_union_left _ (by simp)⟩, rfl, rfl⟩
    rcases Finset.mem_union.mp hr with h | h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.mp h]
        exact Nat.prime_three
    · exact Nat.prime_of_mem_primeFactors h
  have pq : p ≠ q := fun h => by
    have e := congrArg Subtype.val h
    omega
  let F : Fin 2 → Series := ![G, L]
  have F0 (s : Fin 2) : PowerSeries.constantCoeff (F s) = 0 := by
    fin_cases s
    · exact hG.1
    · exact hL.1
  have op (f : Series) : applyOp S (den p q) f = f - V 2 f - V 3 f := by
    rw [den, opSub, opSub, opOne, opVar, opVar, hp, hq]
  have eqF (s : Fin 2) : applyOp S (den p q) (F s) = basisSeed (seeds s) := by
    rw [op]
    fin_cases s
    · change G - V 2 G - V 3 G = basisSeed none
      rw [I4Base.SeedBox.impulseSeed_eq_X]
      exact ((PrincipalNotation.pascal_iff G).mp hG).2
    · change L - V 2 L - V 3 L = basisSeed (some Thin.Cons.labelOne)
      rw [hL.2, Thin.Cons.basisSeed_one]
      exact CandidateI.Opening.unitSeries_eq.symm
  obtain ⟨conv, eulerInd⟩ := euler_values hS pq hb sub F0 eqF nz v φ lt
  obtain ⟨yAbs, yInd⟩ := ordinary_values φ F (a := fun j => α ^ b ^ j) (fun j => pow_ne_zero _ nz) (fun s j k => conv ((s, j), k)) eulerInd
  refine ⟨fun k j => ⟨yAbs 0 j k, yAbs 1 j k⟩, ?_⟩
  let ε : (ℕ × ℕ) ⊕ (ℕ × ℕ) → (Fin 2 × ℕ) × ℕ := Sum.elim (fun u => ((0, u.2), u.1)) fun u => ((1, u.2), u.1)
  have inj : Function.Injective ε := by
    rintro (⟨k, j⟩ | ⟨k, j⟩) (⟨k', j'⟩ | ⟨k', j'⟩) h <;> simp_all [ε]
  have h := yInd.comp ε inj
  convert h using 1
  funext u
  rcases u with u | u <;> rfl

end
end CandidateI.Text.OrbitDerivatives
