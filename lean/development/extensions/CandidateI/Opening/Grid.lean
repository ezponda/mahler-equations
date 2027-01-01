import CandidateI.Opening.Ordered
import CandidateI.PlaceCompositions
import CandidateI.Trace.Examples
import CandidateI.Trace.Ordinary

/-!
# The introduction of Article I: the grid of arguments, the denominators and the limiting support of `G_S`

* `opening_grid`: Section 1, "The opening example", the paragraph on a rectangle of iterates: the last row and column of
  `G(α^{2^i 3^j})`, rank `19` on the `10 × 10` grid, and degree `57` for the `300` numbers with two derivatives.
* `ordered_denominators`: Section 1, "Ordered factorizations": the symbols `1/(1 - ∑_{p ∈ S_i} X_p)` and their pairwise coprime
  denominators.
* `ordered_limiting`: the limiting support of `G_S` is the whole simplex.

No external input.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial
open I4Descenso (Place evaluationField)
open I4Base.SeedBox (rectanglePrimes rectangleLengths rectangleSize rectanglePrimeSet jets)

noncomputable section
namespace CandidateI.Opening

/-! ## The grid -/

section Grid

theorem prod_two_three {M : Type} [CommMonoid M] (F : ℕ → M) : ∏ p : rectanglePrimes, F p.val = F 2 * F 3 := by
  rw [Finset.prod_coe_sort rectanglePrimes F]
  exact Finset.prod_pair (by decide)

/-- The pair `(i, j)` as the exponent of `2^i 3^j` in the box of `I4Base.Grid`. -/
def gridPoint (m n : ℕ) : Fin m × Fin n ≃ I4Base.Grid (rectangleLengths m n) where
  toFun x := ⟨Finsupp.equivFunOnFinite.symm fun p => if p.val = 2 then x.1.val else x.2.val, fun p => by
    change (if p.val = 2 then x.1.val else x.2.val) < if p.val = 2 then m else n
    split_ifs
    · exact x.1.isLt
    · exact x.2.isLt⟩
  invFun a := (⟨a.val ⟨2, by decide⟩, a.property ⟨2, by decide⟩⟩, ⟨a.val ⟨3, by decide⟩, a.property ⟨3, by decide⟩⟩)
  left_inv x := rfl
  right_inv a := by
    refine Subtype.ext (Finsupp.ext fun p => ?_)
    obtain ⟨p, hp⟩ := p
    have h : p = 2 ∨ p = 3 := by simpa [rectanglePrimes] using hp
    rcases h with rfl | rfl <;> rfl

theorem index_gridPoint {m n : ℕ} (x : Fin m × Fin n) :
    index rectanglePrimes (gridPoint m n x).val = 2 ^ x.1.val * 3 ^ x.2.val := by
  unfold index
  have h := prod_two_three fun q => q ^ if q = 2 then x.1.val else x.2.val
  rw [ite_eq_left rfl, ite_eq_right (by decide)] at h
  exact h

theorem outer_gridPoint {m n : ℕ} (x : Fin m × Fin n) :
    I4Base.Outer (gridPoint m n x) ↔ x.1.val + 1 = m ∨ x.2.val + 1 = n := by
  constructor
  · rintro ⟨⟨p, hp⟩, e⟩
    have h : p = 2 ∨ p = 3 := by simpa [rectanglePrimes] using hp
    rcases h with rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
  · rintro (e | e)
    · exact ⟨⟨2, by decide⟩, e⟩
    · exact ⟨⟨3, by decide⟩, e⟩

theorem rim_size {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∏ p, rectangleLengths m n p) - ∏ p, (rectangleLengths m n p - 1) = m + n - 1 := by
  have h := rectangleSize hm hn
  unfold I4Base.boxSize at h
  omega

end Grid

section Values
variable {F : Type} [NormedField F] {φ : K →+* F}

/-- Division of a value by `z`. -/
theorem absolute_div_X {z y : F} (nz : z ≠ 0) {g : Series} (h : Absolute φ z (PowerSeries.X * g) y) :
    Absolute φ z g (z⁻¹ * y) := by
  have step (n : ℕ) : placeTerm φ z (PowerSeries.X * g) (n + 1) = z * placeTerm φ z g n := by
    simp only [placeTerm, PowerSeries.coeff_succ_X_mul]
    ring
  have zero : placeTerm φ z (PowerSeries.X * g) 0 = 0 := by simp [placeTerm]
  constructor
  · have s := (hasSum_nat_add_iff' 1).mpr h.1
    simp only [Finset.sum_range_one, zero, sub_zero, step] at s
    have t := s.mul_left z⁻¹
    simpa only [inv_mul_cancel_left₀ nz] using t
  · have s := (summable_nat_add_iff 1).mpr h.2
    simp only [step, norm_mul] at s
    exact (summable_mul_left_iff (norm_ne_zero_iff.mpr nz)).mp s

theorem X_mul_derivative (G : Series) : PowerSeries.X * PowerSeries.derivative G = euler 1 G := by
  refine PowerSeries.ext fun n => ?_
  rw [coeffEuler]
  cases n with
  | zero => simp [eulerLet]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, eulerLet]
    push_cast
    ring

theorem X_mul_derivative_two (G : Series) :
    PowerSeries.X * (PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative G)) =
      euler 2 G + (-1 : K) • euler 1 G := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, PowerSeries.coeff_smul, coeffEuler, coeffEuler, eulerLet, eulerLet]
  rcases n with _ | _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative]
    push_cast
    simp only [smul_eq_mul]
    ring

end Values

section Theorem

/-- **Article I, Section 1, "The opening example"**, the paragraph on a rectangle of iterates. Let `α ≠ 0` be algebraic and `v` a place
of a number field with an embedding `φ` such that `|φ(α)| < 1`. Write `β i j = φ(α)^{2^i 3^j}` and `g k w` for the value of the `k`-th
derivative of `G` at `w`. Then

* `G`, `G'` and `G''` converge absolutely at every `β i j`, and `G(β i j) = β i j + G(β (i+1) j) + G(β i (j+1))`;
* on an `m × n` grid the values in the last row and column are algebraically independent over `K` and generate the field of all the
  values, whose transcendence degree is `m + n - 1`; on the `5 × 5` grid they are nine;
* on the `10 × 10` grid the degree is `19`;
* the `300` numbers `G^{(k)}(β i j)`, `k ≤ 2`, `i, j < 10`, have transcendence degree `57`.

Uses: none (Corollary 16.4 for two primes). Difference: the place may belong to any number field; the given complex embedding is the
case of an infinite place and `φ = embed`. -/
theorem opening_grid {G : Series} (hG : Pascal G) {α : K} (nz : α ≠ 0) {E : Type} [Field E]
    [NumberField E] (v : Place E) (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let β : ℕ → ℕ → evaluationField v := fun i j => φ α ^ (2 ^ i * 3 ^ j)
    let g : ℕ → evaluationField v → evaluationField v := fun k w =>
      ∑' n, placeTerm φ w (PowerSeries.derivative^[k] G) n
    (∀ k i j, k ≤ 2 → Absolute φ (β i j) (PowerSeries.derivative^[k] G) (g k (β i j))) ∧
    (∀ i j, g 0 (β i j) = β i j + g 0 (β (i + 1) j) + g 0 (β i (j + 1))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      let y : Fin m × Fin n → evaluationField v := fun x => g 0 (β x.1 x.2)
      let rim : {x : Fin m × Fin n // x.1.val + 1 = m ∨ x.2.val + 1 = n} → evaluationField v := fun x => y x.val
      AlgebraicIndependent K rim ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range rim) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = ((m + n - 1 : ℕ) : Cardinal)) ∧
    Fintype.card {x : Fin 5 × Fin 5 // x.1.val + 1 = 5 ∨ x.2.val + 1 = 5} = 9 ∧
    Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range fun x : Fin 10 × Fin 10 => g 0 (β x.1 x.2))) = 19 ∧
    Fintype.card ((Fin 10 × Fin 10) × Fin 3) = 300 ∧
    Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range fun x : (Fin 10 × Fin 10) × Fin 3 => g x.2 (β x.1.1 x.1.2))) = 57 := by
  classical
  intro _ β g
  have hs := rectanglePrimeSet
  have sn : rectanglePrimes.Nonempty := ⟨2, by decide⟩
  have size : rectanglePrimes.card ≤ 2 := by decide
  have eqn : G - ∑ p : rectanglePrimes, V p.val G = basisSeed none := by
    have h : ∑ p : rectanglePrimes, V p.val G = V 2 G + V 3 G := by
      rw [Finset.sum_coe_sort rectanglePrimes (fun q => V q G)]
      exact Finset.sum_pair (by decide)
    rw [h, I4Base.SeedBox.impulseSeed_eq_X, ← hG.2]
    ring
  have seed := PlaceCompositions.equation_of_seed hG.1 eqn
  have pos (i j : ℕ) : 0 < 2 ^ i * 3 ^ j := by positivity
  have bnz (i j : ℕ) : β i j ≠ 0 := pow_ne_zero _ ((map_ne_zero φ).mpr nz)
  -- the Euler derivatives
  have eulerAt (m n k : ℕ) := PlaceCompositions.seedValues (φ := φ) (α := α) hs none (rectangleLengths m n) k lt
  have jetsAt (m n k : ℕ) := PlaceCompositions.euler_of_specialization hs sn seed (rectangleLengths m n) k lt
    (eulerAt m n k).choose (eulerAt m n k).choose_spec
    (I4Contacto.Run102.firstAtPlace hs size
      (fun i => I4Base.SeedBox.jetSolutions hs seed (I4Base.SeedBox.rimInclusion i)) v φ nz lt).1.1
  let u : ℕ → evaluationField v → evaluationField v := fun k w => ∑' n, placeTerm φ w (euler k G) n
  have uAbs (k i j : ℕ) : Absolute φ (β i j) (euler k G) (u k (β i j)) := by
    let x : Fin (i + 1) × Fin (j + 1) := (⟨i, i.lt_succ_self⟩, ⟨j, j.lt_succ_self⟩)
    have h := (jetsAt (i + 1) (j + 1) (k + 1)).1 (gridPoint (i + 1) (j + 1) x, ⟨k, k.lt_succ_self⟩)
    have e : jets (rectangleLengths (i + 1) (j + 1)) G (k + 1) (gridPoint (i + 1) (j + 1) x, ⟨k, k.lt_succ_self⟩) =
        V (2 ^ i * 3 ^ j) (euler k G) := by
      change V (index rectanglePrimes (gridPoint (i + 1) (j + 1) x).val) (euler k G) = _
      rw [index_gridPoint]
    rw [e] at h
    have a := (absolute_V (pos i j)).mp h
    have t : u k (β i j) = _ := a.1.tsum_eq
    rw [t]
    exact a
  have g0 : g 0 = u 0 := by
    have : euler 0 G = G := PowerSeries.ext fun n => by rw [coeffEuler, eulerLet, pow_zero, one_mul]
    funext w
    change ∑' n, placeTerm φ w G n = ∑' n, placeTerm φ w (euler 0 G) n
    rw [this]
  have a0 (i j : ℕ) : Absolute φ (β i j) G (g 0 (β i j)) := by
    have : euler 0 G = G := PowerSeries.ext fun n => by rw [coeffEuler, eulerLet, pow_zero, one_mul]
    have h := uAbs 0 i j
    rwa [this, ← g0] at h
  have a1 (i j : ℕ) : Absolute φ (β i j) (PowerSeries.derivative G) ((β i j)⁻¹ * u 1 (β i j)) :=
    absolute_div_X (bnz i j) (by rw [X_mul_derivative]; exact uAbs 1 i j)
  have a2 (i j : ℕ) : Absolute φ (β i j) (PowerSeries.derivative (PowerSeries.derivative G))
      ((β i j)⁻¹ * ((β i j)⁻¹ * (u 2 (β i j) + φ (-1) * u 1 (β i j)))) :=
    absolute_div_X (bnz i j) (absolute_div_X (bnz i j) (by
      rw [X_mul_derivative_two]
      exact (uAbs 2 i j).add (CandidateI.Trace.Ordinary.absolute_smul (-1) (uAbs 1 i j))))
  have g1 (i j : ℕ) : g 1 (β i j) = (β i j)⁻¹ * u 1 (β i j) := (a1 i j).1.tsum_eq
  have g2 (i j : ℕ) : g 2 (β i j) = (β i j)⁻¹ * ((β i j)⁻¹ * (u 2 (β i j) + φ (-1) * u 1 (β i j))) :=
    (a2 i j).1.tsum_eq
  -- the values on the grid
  have values (m n k : ℕ) : (fun x : (Fin m × Fin n) × Fin k => u x.2 (β x.1.1 x.1.2)) =
      values51 φ α (jets (rectangleLengths m n) G k) ∘ ((gridPoint m n).prodCongr (Equiv.refl (Fin k))) := by
    funext x
    have h := (jetsAt m n k).1 (gridPoint m n x.1, x.2)
    have h' : Absolute φ (φ α) (V (2 ^ x.1.1.val * 3 ^ x.1.2.val) (euler x.2.val G))
        (values51 φ α (jets (rectangleLengths m n) G k) (gridPoint m n x.1, x.2)) := by
      rw [← index_gridPoint x.1]
      exact h
    exact ((absolute_V (pos _ _)).mp h').1.tsum_eq
  have rangeU (m n k : ℕ) : Set.range (fun x : (Fin m × Fin n) × Fin k => u x.2 (β x.1.1 x.1.2)) =
      Set.range (values51 φ α (jets (rectangleLengths m n) G k)) := by
    rw [values]
    exact (Equiv.surjective _).range_comp _
  have grid (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      let y : Fin m × Fin n → evaluationField v := fun x => g 0 (β x.1 x.2)
      let rim : {x : Fin m × Fin n // x.1.val + 1 = m ∨ x.2.val + 1 = n} → evaluationField v := fun x => y x.val
      AlgebraicIndependent K rim ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range rim) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = ((m + n - 1 : ℕ) : Cardinal) := by
    intro y rim
    obtain ⟨-, ai, fields, rank, -⟩ := jetsAt m n 1
    let e (x : {x : Fin m × Fin n // x.1.val + 1 = m ∨ x.2.val + 1 = n}) :
        I4Base.Rim (rectangleLengths m n) × Fin 1 := (⟨gridPoint m n x.val, (outer_gridPoint x.val).mpr x.property⟩, 0)
    have inj : Function.Injective e := fun x y h =>
      Subtype.ext ((gridPoint m n).injective (congrArg Subtype.val (congrArg Prod.fst h)))
    have surj : Function.Surjective e := fun ⟨a, j⟩ => by
      refine ⟨⟨(gridPoint m n).symm a.val, (outer_gridPoint _).mp ?_⟩, ?_⟩
      · rw [Equiv.apply_symm_apply]
        exact a.property
      · refine Prod.ext (Subtype.ext (Equiv.apply_symm_apply _ _)) (Subsingleton.elim _ _)
    have rimEq : rim = (values51 φ α (jets (rectangleLengths m n) G 1) ∘ I4Base.SeedBox.rimInclusion) ∘ e := by
      funext x
      have h := congrFun (values m n 1) (x.val, 0)
      change g 0 (β x.val.1 x.val.2) = _
      rw [g0]
      exact h
    have yRange : Set.range y = Set.range (values51 φ α (jets (rectangleLengths m n) G 1)) := by
      rw [← rangeU]
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, 0), by change u 0 _ = g 0 _; rw [g0]⟩
      · rintro ⟨⟨x, j⟩, rfl⟩
        obtain rfl := Subsingleton.elim j 0
        exact ⟨x, by change g 0 _ = u 0 _; rw [g0]⟩
    refine ⟨rimEq ▸ ai.comp e inj, ?_, ?_⟩
    · rw [yRange, rimEq, surj.range_comp]
      exact fields
    · rw [yRange, rank, rim_size hm hn, mul_one]
  have fieldEq : IntermediateField.adjoin K
        (Set.range fun x : (Fin 10 × Fin 10) × Fin 3 => g x.2 (β x.1.1 x.1.2)) =
      IntermediateField.adjoin K (Set.range fun x : (Fin 10 × Fin 10) × Fin 3 => u x.2 (β x.1.1 x.1.2)) := by
    have bmem (L : IntermediateField K (evaluationField v)) (i j : ℕ) : β i j ∈ L := by
      have h := L.algebraMap_mem (α ^ (2 ^ i * 3 ^ j))
      rw [map_pow] at h
      exact h
    have cmem (L : IntermediateField K (evaluationField v)) (c : K) : φ c ∈ L := L.algebraMap_mem c
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨⟨⟨i, j⟩, k⟩, rfl⟩
      let L := IntermediateField.adjoin K
        (Set.range fun x : (Fin 10 × Fin 10) × Fin 3 => u x.2 (β x.1.1 x.1.2))
      have mem (k : Fin 3) : u k (β i j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨((i, j), k), rfl⟩
      have binv : (β i j)⁻¹ ∈ L := L.inv_mem (bmem L i j)
      change g k (β i j) ∈ L
      fin_cases k
      · change g 0 (β i j) ∈ L
        rw [g0]
        exact mem 0
      · change g 1 (β i j) ∈ L
        rw [g1]
        exact L.mul_mem binv (mem 1)
      · change g 2 (β i j) ∈ L
        rw [g2]
        exact L.mul_mem binv (L.mul_mem binv (L.add_mem (mem 2) (L.mul_mem (cmem L _) (mem 1))))
    · rintro _ ⟨⟨⟨i, j⟩, k⟩, rfl⟩
      let L := IntermediateField.adjoin K
        (Set.range fun x : (Fin 10 × Fin 10) × Fin 3 => g x.2 (β x.1.1 x.1.2))
      have mem (k : Fin 3) : g k (β i j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨((i, j), k), rfl⟩
      have u1 : u 1 (β i j) = β i j * g 1 (β i j) := by rw [g1, mul_inv_cancel_left₀ (bnz _ _)]
      have u2 : u 2 (β i j) = β i j * (β i j * g 2 (β i j)) - φ (-1) * u 1 (β i j) := by
        rw [g2, mul_inv_cancel_left₀ (bnz _ _), mul_inv_cancel_left₀ (bnz _ _), add_sub_cancel_right]
      have m1 : u 1 (β i j) ∈ L := u1 ▸ L.mul_mem (bmem L i j) (mem 1)
      change u k (β i j) ∈ L
      fin_cases k
      · change u 0 (β i j) ∈ L
        rw [← g0]
        exact mem 0
      · exact m1
      · change u 2 (β i j) ∈ L
        rw [u2]
        exact L.sub_mem (L.mul_mem (bmem L i j) (L.mul_mem (bmem L i j) (mem 2))) (L.mul_mem (cmem L _) m1)
  refine ⟨?_, ?_, grid, by decide, ?_, by simp, ?_⟩
  · intro k i j hk
    interval_cases k
    · exact a0 i j
    · rw [g1]
      exact a1 i j
    · rw [g2]
      exact a2 i j
  · intro i j
    have two : β i j ^ 2 = β (i + 1) j := by
      change (φ α ^ _) ^ 2 = φ α ^ _
      rw [← pow_mul]
      congr 1
      ring
    have three : β i j ^ 3 = β i (j + 1) := by
      change (φ α ^ _) ^ 3 = φ α ^ _
      rw [← pow_mul]
      congr 1
      ring
    have h1 : Absolute φ (β i j ^ 2) G (g 0 (β (i + 1) j)) := by
      rw [two]
      exact a0 (i + 1) j
    have h2 : Absolute φ (β i j ^ 3) G (g 0 (β i (j + 1))) := by
      rw [three]
      exact a0 i (j + 1)
    exact value_relation hG (a0 i j) h1 h2
  · exact_mod_cast (grid 10 10 (by norm_num) (by norm_num)).2.2
  · rw [fieldEq, rangeU, (jetsAt 10 10 3).2.2.2.1, rim_size (by norm_num) (by norm_num)]
    norm_num

end Theorem

/-! ## The denominators and the limiting support -/

section Denominators
variable {T : Alphabet}

/-- `1 - ∑_{p ∈ S} X_p`, in the variables of `T`. -/
def orderedDen (T : Alphabet) (S : Finset ℕ) : MvPolynomial T K := 1 - ∑ p : T, if p.val ∈ S then X p else 0

/-- The weights of `1 - ∑_{p ∈ S} X_p`. -/
def orderedWeight (T : Alphabet) (S : Finset ℕ) (p : T) : K := if p.val ∈ S then 1 else 0

theorem orderedDen_eq (S : Finset ℕ) : orderedDen T S = I4Base.den T (orderedWeight T S) := by
  rw [orderedDen, I4Base.den, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun p _ => ?_)
  unfold orderedWeight
  split_ifs
  · rw [map_neg, map_one]
    exact (neg_one_mul (X p : MvPolynomial T K)).symm
  · simp

/-- The seed of `G_S` is `z` and its symbol is the inverse of `1 - ∑_{p ∈ S} X_p`. -/
theorem ordered_symbol (hT : PrimeSet T) {S : Finset ℕ} (sub : S ⊆ T) {B : RowRing T}
    (inv : (orderedDen T S : RowRing T) * B = 1) : orderedSeries S = operateRow hT B PowerSeries.X := by
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hT p (sub hp)
  have zero := orderedSeries_zero hS
  refine (operateRow_from_inverse hT (orderedDen T S) B (by rw [mul_comm]; exact inv) zero ?_).symm
  rw [orderedDen_eq, I4Base.SeedBox.denAction hT _ zero]
  have s : ∑ p : T, orderedWeight T S p • V p.val (orderedSeries S) = ∑ p ∈ S, V p (orderedSeries S) := by
    have t (p : T) : orderedWeight T S p • V p.val (orderedSeries S) =
        (fun q => if q ∈ S then V q (orderedSeries S) else 0) p.val := by
      change (if p.val ∈ S then (1 : K) else 0) • _ = if p.val ∈ S then _ else _
      split_ifs
      · rw [one_smul]
      · rw [zero_smul]
    rw [Finset.sum_congr rfl fun p _ => t p]
    refine (Finset.sum_coe_sort T fun q => if q ∈ S then V q (orderedSeries S) else 0).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  rw [s]
  exact sub_eq_iff_eq_add.mpr (orderedSeries_eq hS)

/-- **Article I, Section 1, "Ordered factorizations"** (label `orderedfact`), proof: for distinct nonempty finite prime sets
`S_i ⊆ T` the series `G_{S_i}` has seed `z` and symbol `1/(1 - ∑_{p ∈ S_i} X_p)`, and the denominators are pairwise coprime.
Uses: none. -/
theorem ordered_denominators (hT : PrimeSet T) {I : Type} (S : I → Finset ℕ) (sub : ∀ i, S i ⊆ T)
    (ne : ∀ i, (S i).Nonempty) (inj : Function.Injective S) :
    (∃ B : I → RowRing T, ∀ i, (orderedDen T (S i) : RowRing T) * B i = 1 ∧
      orderedSeries (S i) = operateRow hT (B i) PowerSeries.X) ∧
    ∀ i j, i ≠ j → IsRelPrime (orderedDen T (S i)) (orderedDen T (S j)) := by
  have nz (i : I) : orderedWeight T (S i) ≠ 0 := by
    obtain ⟨p, hp⟩ := ne i
    intro h
    have := congrFun h ⟨p, sub i hp⟩
    rw [orderedWeight, ite_eq_left hp] at this
    exact one_ne_zero this
  constructor
  · have unit (i : I) : IsUnit (orderedDen T (S i) : RowRing T) := by
      rw [orderedDen_eq, MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, I4Base.origin]
      exact isUnit_one
    choose B hB using fun i => (unit i).exists_right_inv
    exact ⟨B, fun i => ⟨hB i, ordered_symbol hT (sub i) (hB i)⟩⟩
  · intro i j ij
    rw [orderedDen_eq, orderedDen_eq]
    refine (I4Base.denPrime (nz i)).irreducible.isRelPrime_iff_not_dvd.mpr fun h => ij (inj ?_)
    have w := I4Base.denSeparate (nz i) (nz j) h
    have mem (p : T) : p.val ∈ S i ↔ p.val ∈ S j := by
      have e := congrFun w p
      unfold orderedWeight at e
      by_cases a : p.val ∈ S i <;> by_cases b : p.val ∈ S j <;> simp [a, b] at e ⊢
    exact Finset.ext fun p => ⟨fun h => (mem ⟨p, sub i h⟩).mp h, fun h => (mem ⟨p, sub j h⟩).mpr h⟩

open Trace.Cones Trace.Examples Trace.Entries Thin.Final in
/-- **Article I, Section 1, "Ordered factorizations"** (label `orderedfact`), proof: the limiting support of `G_S` is the whole
simplex. `B` is the symbol `1/(1 - ∑_{p ∈ S} X_p)` of `G_S` at the seed `z`. Stated for every finite prime set `S`; the paper needs it
for `|S| ≥ 3`.
Uses: none. -/
theorem ordered_limiting {S : Alphabet} (hS : PrimeSet S) :
    ∃ B : RowRing S, (orderedDen S S : RowRing S) * B = 1 ∧
      orderedSeries S = operateRow hS B PowerSeries.X ∧
      limitingSupport (column (none : Option Label) fun _ : Unit => B) = Thin.Fam.simplex S := by
  let i : Fin S.card → S := S.equivFin.symm
  have inv : (orderedDen S S : RowRing S) * geo (axes i) = 1 := by
    have h := geo_mul (axes_ne i)
    rw [mul_comm] at h
    rw [← h]
    refine congrArg (· * geo (axes i)) ?_
    change MvPolynomial.coeToMvPowerSeries.ringHom (orderedDen S S) = _
    rw [orderedDen, map_sub, map_one, map_sum]
    refine congrArg (1 - ·) ?_
    rw [← Equiv.sum_comp S.equivFin.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (S.equivFin.symm k).2, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    rfl
  refine ⟨geo (axes i), inv, ordered_symbol hS subset_rfl inv, ?_⟩
  rw [axes_limiting hS none i, simplex_eq]
  exact congrArg _ (S.equivFin.symm.surjective.range_comp fun p => (Pi.single p 1 : S → ℝ))

end Denominators

end CandidateI.Opening
