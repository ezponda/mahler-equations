import ArticleOne.I4ContactoShort
import ArticleOne.I4ContactoSimplex
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Lemma 6.1 (`shortmultiple`): short multiples

Article I, Section 6.1 (`transfer.tex`, lines 46 to 73). The development proves an abstract
pigeonhole statement (`I4Contacto.shortMultiple`). Here it is applied to the printed count: the
cofactor `V` runs over polynomials of degree at most `d - u` over a number field `E`, with integer
coordinates in a fixed basis of `E` over `ℚ`.
-/

set_option autoImplicit false

open MvPolynomial I4Contacto
open scoped Classical

noncomputable section
namespace CandidateI.Printed

/-- `D_j = binom(t + j, t)`, the number of monomials of degree at most `j` in `t` variables. -/
def monomialCount (t j : ℕ) : ℕ := (t + j).choose t

/-- `δ_{t,d,u} = 1 - D_{d-u}/D_d`, the fraction of conditions left to impose. -/
def missingFraction (t d u : ℕ) : ℝ := 1 - (monomialCount t (d - u) : ℝ) / monomialCount t d

section
variable {σ ι E : Type} [Field E] [NumberField E] [Fintype ι]

/-- The polynomials `P` on prescribed monomials, with integer coefficients in `[0, exp A]`. -/
def coefficientBox (mons : Finset (σ →₀ ℕ)) (A : ℝ) : Set (MvPolynomial σ ℤ) :=
  {P | P.support ⊆ mons ∧ ∀ m, 0 ≤ P.coeff m ∧ (P.coeff m : ℝ) ≤ Real.exp A}

/-- The cofactors `V` of degree at most `n`, each coefficient having integer coordinates in
`[0, exp B]` in the basis `ω`. -/
def cofactorBox (ω : Module.Basis ι ℚ E) (t n : ℕ) (B : ℝ) : Set (MvPolynomial (Fin t) E) :=
  {V | V.totalDegree ≤ n ∧ ∀ m i, ∃ k : ℤ, ω.repr (V.coeff m) i = k ∧ 0 ≤ k ∧ (k : ℝ) ≤ Real.exp B}

/-- The polynomial with the given integer coefficients on the prescribed monomials. -/
def onMonomials (mons : Finset (σ →₀ ℕ)) : (Fin mons.card → ℤ) →+ MvPolynomial σ ℤ where
  toFun v := ∑ i, monomial (mons.equivFin.symm i).val (v i)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem onMonomials_coeff (mons : Finset (σ →₀ ℕ)) (v : Fin mons.card → ℤ) (i : Fin mons.card) :
    (onMonomials mons v).coeff (mons.equivFin.symm i).val = v i := by
  change (∑ j, monomial (mons.equivFin.symm j).val (v j) : MvPolynomial σ ℤ).coeff _ = _
  rw [coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro j _ ne
    rw [coeff_monomial, ite_eq_right]
    exact fun e => ne (mons.equivFin.symm.injective (Subtype.ext e))
  · exact fun h => absurd (Finset.mem_univ i) h

theorem onMonomials_coeff_out (mons : Finset (σ →₀ ℕ)) (v : Fin mons.card → ℤ) {m : σ →₀ ℕ}
    (h : m ∉ mons) : (onMonomials mons v).coeff m = 0 := by
  change (∑ j, monomial (mons.equivFin.symm j).val (v j) : MvPolynomial σ ℤ).coeff _ = _
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_monomial, ite_eq_right]
  exact fun e => h (e ▸ (mons.equivFin.symm j).property)

theorem onMonomials_support (mons : Finset (σ →₀ ℕ)) (v : Fin mons.card → ℤ) :
    (onMonomials mons v).support ⊆ mons := by
  intro m hm
  by_contra h
  exact mem_support_iff.mp hm (onMonomials_coeff_out mons v h)

/-- The coordinates of a cofactor: pairs of a monomial of degree at most `n` and a basis vector. -/
abbrev Coordinates (t n : ℕ) (ι : Type) := ↥(simplex (Fin t) n) × ι

theorem card_coordinates (ω : Module.Basis ι ℚ E) (t n : ℕ) :
    Fintype.card (Coordinates t n ι) = Module.finrank ℚ E * monomialCount t n := by
  rw [Fintype.card_prod, Fintype.card_coe, simplexCard, Fintype.card_fin,
    Module.finrank_eq_card_basis ω, mul_comm, monomialCount, Nat.choose_symm_add]

/-- The cofactor with the given integer coordinates. -/
def cofactor (ω : Module.Basis ι ℚ E) (t n : ℕ) {m b : ℕ}
    (e : Fin m ≃ Coordinates t n ι) (w : Fin m → Fin (b + 1)) : MvPolynomial (Fin t) E :=
  ∑ x : ↥(simplex (Fin t) n), monomial x.val (∑ i, ((w (e.symm (x, i))).val : ℚ) • ω i)

theorem cofactor_coeff (ω : Module.Basis ι ℚ E) (t n : ℕ) {m b : ℕ}
    (e : Fin m ≃ Coordinates t n ι) (w : Fin m → Fin (b + 1)) (x : ↥(simplex (Fin t) n)) (i : ι) :
    ω.repr ((cofactor ω t n e w).coeff x.val) i = (w (e.symm (x, i))).val := by
  have c : (cofactor ω t n e w).coeff x.val = ∑ i, ((w (e.symm (x, i))).val : ℚ) • ω i := by
    rw [cofactor, coeff_sum, Finset.sum_eq_single x]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro y _ ne
      rw [coeff_monomial, ite_eq_right fun h => ne (Subtype.ext h)]
    · exact fun h => absurd (Finset.mem_univ x) h
  rw [c, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem cofactor_coeff_out (ω : Module.Basis ι ℚ E) (t n : ℕ) {m b : ℕ}
    (e : Fin m ≃ Coordinates t n ι) (w : Fin m → Fin (b + 1)) {y : Fin t →₀ ℕ}
    (h : y ∉ simplex (Fin t) n) : (cofactor ω t n e w).coeff y = 0 := by
  rw [cofactor, coeff_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [coeff_monomial, ite_eq_right]
  rintro rfl
  exact h x.property

theorem cofactor_injective (ω : Module.Basis ι ℚ E) (t n : ℕ) {m b : ℕ}
    (e : Fin m ≃ Coordinates t n ι) :
    Function.Injective (cofactor ω t n e (b := b)) := by
  intro v w h
  funext j
  obtain ⟨⟨x, i⟩, rfl⟩ := e.symm.surjective j
  have := cofactor_coeff ω t n e v x i
  rw [h, cofactor_coeff ω t n e w x i] at this
  exact Fin.ext (by exact_mod_cast this.symm)

/-- **Lemma 6.1 (`shortmultiple`).** Let `E` be a number field of degree `e` and let `R ∈ E[Y]` have
degree `u`, where `Y` has `t` entries and `1 ≤ u ≤ d`. Let `P` range over polynomials with `N`
prescribed monomials and integer coefficients in `[0, exp A]`. Let `V` range over `E[Y]` of degree at
most `d - u`, each coefficient having integer coordinates in `[0, exp B']` in a fixed basis of `E`
over `ℚ`. Let `Ψ` be an additive map from the polynomials `P` to `E[Y]`, with values of degree at
most `d`. Suppose `A, B' > 0`, `η ≥ 0`,
`log #{Ψ(P) - R V} ≤ e (B' + η) D_d` and `A N > e D_d (B' δ_{t,d,u} + η)`. Then some nonzero integer
polynomial on the same monomials, with coefficients of absolute value at most `exp A`, has image
divisible by `R`. -/
theorem short_multiples (ω : Module.Basis ι ℚ E) {t d u : ℕ} (_hu : 1 ≤ u) (_hud : u ≤ d)
    (R : MvPolynomial (Fin t) E) (nz : R ≠ 0) (_deg : R.totalDegree = u)
    (mons : Finset (σ →₀ ℕ)) (Ψ : MvPolynomial σ ℤ →+ MvPolynomial (Fin t) E)
    (_values : ∀ P, P.support ⊆ mons → (Ψ P).totalDegree ≤ d)
    {A B η : ℝ} (_hA : 0 < A) (_hB : 0 < B) (_hη : 0 ≤ η)
    (count : Real.log ({Z | ∃ P ∈ coefficientBox mons A, ∃ V ∈ cofactorBox ω t (d - u) B,
      Z = Ψ P - R * V} : Set (MvPolynomial (Fin t) E)).ncard ≤
        Module.finrank ℚ E * (B + η) * monomialCount t d)
    (many : Module.finrank ℚ E * monomialCount t d * (B * missingFraction t d u + η) <
      A * mons.card) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ P.support ⊆ mons ∧
      (∀ m, |(P.coeff m : ℝ)| ≤ Real.exp A) ∧ R ∣ Ψ P := by
  let n := d - u
  let a := ⌊Real.exp A⌋₊
  let b := ⌊Real.exp B⌋₊
  let m := Module.finrank ℚ E * monomialCount t n
  let e : Fin m ≃ Coordinates t n ι :=
    (Fintype.equivFinOfCardEq (card_coordinates ω t n)).symm
  let val : Set (MvPolynomial (Fin t) E) := {Z | ∃ P ∈ coefficientBox mons A,
    ∃ V ∈ cofactorBox ω t (d - u) B, Z = Ψ P - R * V}
  let f : (Fin mons.card → Fin (a + 1)) × (Fin m → Fin (b + 1)) → MvPolynomial (Fin t) E :=
    fun z => (Ψ.comp (onMonomials mons)) (boxVec mons.card a z.1) - R * cofactor ω t n e z.2
  -- the box of polynomials
  have cap {x : ℝ} {k : ℕ} (h : k < ⌊Real.exp x⌋₊ + 1) : (k : ℝ) ≤ Real.exp x :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h)).trans (Nat.floor_le (Real.exp_pos x).le)
  have inP (x : Fin mons.card → Fin (a + 1)) :
      onMonomials mons (boxVec mons.card a x) ∈ coefficientBox mons A := by
    refine ⟨onMonomials_support _ _, fun y => ?_⟩
    by_cases h : y ∈ mons
    · obtain ⟨i, hi⟩ := mons.equivFin.symm.surjective ⟨y, h⟩
      have := onMonomials_coeff mons (boxVec mons.card a x) i
      rw [hi] at this
      rw [this]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      change (((x i).val : ℤ) : ℝ) ≤ _
      rw [Int.cast_natCast]
      exact cap (x i).isLt
    · rw [onMonomials_coeff_out mons _ h]
      exact ⟨le_rfl, by simpa using (Real.exp_pos A).le⟩
  have inV (w : Fin m → Fin (b + 1)) : cofactor ω t n e w ∈ cofactorBox ω t (d - u) B := by
    refine ⟨?_, fun y i => ?_⟩
    · unfold totalDegree
      refine Finset.sup_le fun y hy => (simplexMem y n).mp ?_
      by_contra h
      exact mem_support_iff.mp hy (cofactor_coeff_out ω t n e w h)
    · by_cases h : y ∈ simplex (Fin t) n
      · refine ⟨(w (e.symm (⟨y, h⟩, i))).val, ?_, Int.natCast_nonneg _, ?_⟩
        · have := cofactor_coeff ω t n e w ⟨y, h⟩ i
          rw [this, Int.cast_natCast]
        · rw [Int.cast_natCast]
          exact cap (w _).isLt
      · rw [cofactor_coeff_out ω t n e w h]
        exact ⟨0, by simp, le_rfl, by simpa using (Real.exp_pos B).le⟩
  -- the values are finite in number
  have low {x : ℝ} {k : ℤ} (h0 : 0 ≤ k) (h : (k : ℝ) ≤ Real.exp x) :
      k.toNat < ⌊Real.exp x⌋₊ + 1 := by
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    have : ((k.toNat : ℤ) : ℝ) = k := by rw [Int.toNat_of_nonneg h0]
    rw [← this, Int.cast_natCast] at h
    exact h
  have cover : val ⊆ Set.range f := by
    rintro _ ⟨P, ⟨supp, bound⟩, V, ⟨degree, coord⟩, rfl⟩
    choose k hk h0 h1 using coord
    let x : Fin mons.card → Fin (a + 1) := fun i =>
      ⟨(P.coeff (mons.equivFin.symm i).val).toNat, low (bound _).1 (bound _).2⟩
    let w : Fin m → Fin (b + 1) := fun j =>
      ⟨(k (e j).1.val (e j).2).toNat, low (h0 _ _) (h1 _ _)⟩
    have hP : onMonomials mons (boxVec mons.card a x) = P := by
      ext y
      by_cases h : y ∈ mons
      · obtain ⟨i, hi⟩ := mons.equivFin.symm.surjective ⟨y, h⟩
        have := onMonomials_coeff mons (boxVec mons.card a x) i
        rw [hi] at this
        rw [this]
        change ((P.coeff (mons.equivFin.symm i).val).toNat : ℤ) = _
        rw [Int.toNat_of_nonneg (bound _).1, hi]
      · rw [onMonomials_coeff_out mons _ h]
        by_contra ne
        exact h (supp (mem_support_iff.mpr (Ne.symm ne)))
    have hV : cofactor ω t n e w = V := by
      ext y
      by_cases h : y ∈ simplex (Fin t) n
      · apply ω.repr.injective
        ext i
        rw [cofactor_coeff ω t n e w ⟨y, h⟩ i, hk y i]
        change (((k (e (e.symm (⟨y, h⟩, i))).1.val (e (e.symm (⟨y, h⟩, i))).2).toNat : ℕ) : ℚ) = _
        rw [Equiv.apply_symm_apply]
        have := Int.toNat_of_nonneg (h0 y i)
        exact_mod_cast this
      · rw [cofactor_coeff_out ω t n e w h]
        by_contra ne
        have mem : y ∈ V.support := mem_support_iff.mpr (Ne.symm ne)
        exact h ((simplexMem y n).mpr ((le_totalDegree mem).trans degree))
    exact ⟨(x, w), by
      change Ψ (onMonomials mons (boxVec mons.card a x)) - R * cofactor ω t n e w = _
      rw [hP, hV]⟩
  have finite : val.Finite := (Set.finite_range f).subset cover
  have small : Real.log ((Finset.univ.image f).card : ℝ) ≤
      Module.finrank ℚ E * (B + η) * monomialCount t d := by
    refine le_trans ?_ count
    have sub : (Finset.univ.image f : Set (MvPolynomial (Fin t) E)) ⊆ val := by
      intro Z hZ
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hZ
      exact ⟨_, inP z.1, _, inV z.2, rfl⟩
    have card := Set.ncard_le_ncard sub finite
    rw [Set.ncard_coe_finset] at card
    refine Real.log_le_log ?_ (by exact_mod_cast card)
    exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image f)
  have up (x : ℝ) : x ≤ Real.log (((⌊Real.exp x⌋₊ : ℕ) : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have Dpos : (0 : ℝ) < monomialCount t d := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right t d)
  have big : Module.finrank ℚ E * (B + η) * monomialCount t d < mons.card * A + m * B := by
    have eq : (Module.finrank ℚ E : ℝ) * monomialCount t d * (B * missingFraction t d u + η) =
        Module.finrank ℚ E * (B + η) * monomialCount t d - m * B := by
      unfold missingFraction m n
      push_cast
      field_simp
      ring
    rw [eq] at many
    linarith
  obtain ⟨v, vn, vb, dvd⟩ := shortMultiple R nz (Ψ.comp (onMonomials mons)) (cofactor ω t n e)
    (cofactor_injective ω t n e) (up A) (up B) big (by convert small)
  refine ⟨onMonomials mons v, fun h => vn ?_, onMonomials_support mons v, fun y => ?_, dvd⟩
  · funext i
    rw [← onMonomials_coeff mons v i, h]
    rfl
  · by_cases h : y ∈ mons
    · obtain ⟨i, hi⟩ := mons.equivFin.symm.surjective ⟨y, h⟩
      have := onMonomials_coeff mons v i
      rw [hi] at this
      rw [this, ← Int.cast_abs]
      refine le_trans ?_ (Nat.floor_le (Real.exp_pos A).le)
      exact_mod_cast vb i
    · rw [onMonomials_coeff_out mons v h]
      simpa using (Real.exp_pos A).le

end
end CandidateI.Printed
