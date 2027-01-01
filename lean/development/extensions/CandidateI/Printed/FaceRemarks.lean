import CandidateI.FacePrinted
import CandidateI.PascalMultinomial
import CandidateI.PrincipalNotation

/-!
# The first remark after Theorem 2.8 (`face`)

Article I, Section 2 (`operators.tex`, lines 350 to 354): "Condition (i) covers both `G` and
`∑_{a,c ≥ 0} z^{2^a 3^c}`, giving transcendence at `2/3`." For distinct primes `p, q` the second series is
`F_B` for the fraction `B = ((1 - X_p)(1 - X_q))⁻¹` at the seed `z`, and condition (i) holds with `C = 1`.

For `G` see `pascal_at_two_thirds`; for every `α`, `0 < |α| < 1`, the values of `G` at `α, α², α³` are in
`CandidateI.PrincipalNotation.pascalValues`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial
open CandidateI.PascalMultinomial (coeff_operateRow_X coeff_operateRow_X_zero)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

section TwoPrimes
variable {p q : ℕ}

/-- The fraction `((1 - X_p)(1 - X_q))⁻¹ = ∑_{a,c} X_p^a X_q^c`: all its coefficients are `1`. -/
def allOnes (S : Alphabet) : RowRing S := fun _ => 1

theorem one_sub_mul {S : Alphabet} (x : S) (F : RowRing S) (e : S →₀ ℕ) :
    MvPowerSeries.coeff e ((1 - MvPowerSeries.X x) * F) =
      MvPowerSeries.coeff e F -
        if Finsupp.single x 1 ≤ e then MvPowerSeries.coeff (e - Finsupp.single x 1) F else 0 := by
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  simp only [one_mul]

/-- `(1 - X_p)(1 - X_q) B = 1` for the alphabet `{p, q}`. -/
theorem allOnes_inverse {S : Alphabet} (x y : S) (ne : x ≠ y) (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y) :
    (((1 - X x) * (1 - X y) : MvPolynomial S K) : RowRing S) * allOnes S = 1 := by
  have cast : (((1 - X x) * (1 - X y) : MvPolynomial S K) : RowRing S) =
      (1 - MvPowerSeries.X x) * (1 - MvPowerSeries.X y) := by
    change coeToMvPowerSeries.ringHom _ = _
    simp only [map_mul, map_sub, map_one, coeToMvPowerSeries.ringHom_apply, coe_X]
  have ones (e : S →₀ ℕ) : MvPowerSeries.coeff e (allOnes S) = 1 := rfl
  have single_le (w : S) (e : S →₀ ℕ) : Finsupp.single w 1 ≤ e ↔ e w ≠ 0 := by
    rw [Finsupp.single_le_iff]
    omega
  have inner (e : S →₀ ℕ) : MvPowerSeries.coeff e ((1 - MvPowerSeries.X y) * allOnes S) =
      if e y = 0 then 1 else 0 := by
    rw [one_sub_mul, ones, ones]
    by_cases h : e y = 0
    · rw [ite_eq_left h, ite_eq_right (by rw [single_le]; exact not_not.mpr h), sub_zero]
    · rw [ite_eq_right h, ite_eq_left ((single_le y e).mpr h), sub_self]
  rw [cast, mul_assoc]
  ext e
  rw [one_sub_mul, inner, inner, MvPowerSeries.coeff_one]
  have zero_iff : e = 0 ↔ e x = 0 ∧ e y = 0 := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => ?_⟩
    ext ℓ
    rcases all ℓ with rfl | rfl
    · exact h.1
    · exact h.2
  have sub_y : (e - Finsupp.single x 1 : S →₀ ℕ) y = e y := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne ne.symm, Nat.sub_zero]
  rw [sub_y]
  by_cases hx : e x = 0
  · have none : ¬ Finsupp.single x 1 ≤ e := by
      rw [single_le]
      exact not_not.mpr hx
    rw [ite_eq_right none, sub_zero]
    by_cases hy : e y = 0
    · rw [ite_eq_left hy, ite_eq_left (zero_iff.mpr ⟨hx, hy⟩)]
    · rw [ite_eq_right hy, ite_eq_right fun z => hy (zero_iff.mp z).2]
  · rw [ite_eq_left ((single_le x e).mpr hx), sub_self, ite_eq_right fun z => hx (zero_iff.mp z).1]

/-- The exponent vectors over the alphabet `{x, y}` are the pairs `(a, c)`. -/
def pairs {S : Alphabet} (x y : S) (ne : x ≠ y) (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y) :
    ℕ × ℕ ≃ (S →₀ ℕ) where
  toFun t := Finsupp.single x t.1 + Finsupp.single y t.2
  invFun e := (e x, e y)
  left_inv t := by
    ext
    · change (Finsupp.single x t.1 + Finsupp.single y t.2 : S →₀ ℕ) x = t.1
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne, add_zero]
    · change (Finsupp.single x t.1 + Finsupp.single y t.2 : S →₀ ℕ) y = t.2
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne.symm, zero_add]
  right_inv e := by
    ext ℓ
    rcases all ℓ with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne.symm, zero_add]

theorem index_pairs {S : Alphabet} (x y : S) (ne : x ≠ y) (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y)
    (t : ℕ × ℕ) : index S (pairs x y ne all t) = (x : ℕ) ^ t.1 * (y : ℕ) ^ t.2 := by
  have univ_eq : (Finset.univ : Finset S) = {x, y} := by
    ext ℓ
    simpa using all ℓ
  have hx : pairs x y ne all t x = t.1 := congrArg Prod.fst ((pairs x y ne all).left_inv t)
  have hy : pairs x y ne all t y = t.2 := congrArg Prod.snd ((pairs x y ne all).left_inv t)
  rw [index, univ_eq, Finset.prod_pair ne, hx, hy]

/-- **After Theorem 2.8**: for distinct primes `p, q` and algebraic `0 < |α| < 1` in the given complex
embedding, `∑_{a,c ≥ 0} α^{p^a q^c}` converges absolutely and is transcendental, by condition (i).
Uses: none. -/
theorem two_prime_powers (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) {α : K} (hα : InDisc α) :
    Summable (fun t : ℕ × ℕ => ‖embed α ^ (p ^ t.1 * q ^ t.2)‖) ∧
      Transcendental K (∑' t : ℕ × ℕ, embed α ^ (p ^ t.1 * q ^ t.2)) := by
  let S : Alphabet := {p, q}
  have hs : PrimeSet S := fun ℓ h => by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hp
    · exact Finset.mem_singleton.mp h ▸ hq
  let x : S := ⟨p, Finset.mem_insert_self _ _⟩
  let y : S := ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have xy : x ≠ y := fun e => ne (congrArg Subtype.val e)
  have all (ℓ : S) : ℓ = x ∨ ℓ = y := by
    rcases Finset.mem_insert.mp ℓ.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  let P : MvPolynomial S K := (1 - X x) * (1 - X y)
  have hP : (P : RowRing S) * allOnes S = 1 := allOnes_inverse x y xy all
  have P0 : constantCoeff P = 1 := by simp [P]
  let L : Labels := {none}
  let B : Unit → L → RowRing S := fun _ _ => allOnes S
  let g : Series := I4Base.Operators.action hs (B ())
  have reg : ∀ i j, RegularOperator S (B i j) := fun _ _ =>
    ⟨1, P, P0, hP.trans coe_one.symm⟩
  have spec : Specializes (fun _ : Unit => g) α := by
    refine FacePrinted.face_printed hs hα B reg (fun _ => rfl) (p := p) (q := q) x.2 y.2 ne
      (c := 1) (C := 1) one_pos le_rfl (ι := Empty) (fun k => k.elim) (fun k => k.elim) ?_
    rintro s ⟨-, -, e, rfl, -⟩
    refine Or.inl (le_of_eq ?_)
    have fx : (index S e).factorization p = e x := indexFactor hs e x
    have fy : (index S e).factorization q = e y := indexFactor hs e y
    have eq : (index S e : ℝ) = (p : ℝ) ^ e x * (q : ℝ) ^ e y := by
      have := index_pairs x y xy all (e x, e y)
      rw [show pairs x y xy all (e x, e y) = e from (pairs x y xy all).right_inv e] at this
      exact_mod_cast this
    rw [fx, fy, eq]
    have : (p : ℝ) ^ e x * (q : ℝ) ^ e y ≠ 0 := by
      have h1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h2 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
      positivity
    exact div_self this
  have single : g = operateRow hs (allOnes S) (basisSeed none) := by
    change ∑ j : L, operateRow hs (allOnes S) (basisSeed j.val) = _
    rw [Finset.univ_unique, Finset.sum_singleton]
    rfl
  -- the series is not rational
  have notRational : g ∉ rational := by
    intro h
    have eq : applyOp S P g = expression S L fun _ => 1 :=
      I4Base.Operators.action_clear hs (B ()) P (fun _ => 1) fun _ => hP.trans coe_one.symm
    have dvd := (scalarRational hs (by rintro z; rw [z, map_zero] at P0; exact zero_ne_one P0)
      (I4Base.Operators.action_zero hs (B ())) eq).mp h ⟨none, Finset.mem_singleton_self _⟩
    obtain ⟨C', hC⟩ := dvd
    have := congrArg (eval fun _ : S => (1 : K)) hC
    simp [P] at this
  obtain ⟨conv, v, hv, -, ker⟩ := spec
  have li : LinearIndependent K (cl ∘ fun _ : Unit => g) :=
    linearIndependent_unique_iff.mpr fun e =>
      notRational ((Submodule.Quotient.mk_eq_zero rational).mp e)
  rw [Powers.span_generators_eq_bot α li] at ker
  have tr : Transcendental K (v ()) := (algebraicIndependent_iff_ker_eq_bot.mpr ker).transcendental ()
  -- the terms of the series
  have seedX : basisSeed none = (PowerSeries.X : Series) := impulseSeed
  have inj : Function.Injective fun t : ℕ × ℕ => index S (pairs x y xy all t) :=
    (indexInj hs).comp (pairs x y xy all).injective
  have off (n : ℕ) (hn : n ∉ Set.range fun t : ℕ × ℕ => index S (pairs x y xy all t)) :
      term g (embed α) n = 0 := by
    have : n ∉ Set.range (index S) := by
      rintro ⟨e, rfl⟩
      exact hn ⟨(pairs x y xy all).symm e, by simp⟩
    rw [term, single, seedX, coeff_operateRow_X_zero hs _ this, map_zero, zero_mul]
  have on (t : ℕ × ℕ) : term g (embed α) (index S (pairs x y xy all t)) =
      embed α ^ (p ^ t.1 * q ^ t.2) := by
    rw [term, single, seedX, coeff_operateRow_X hs, index_pairs]
    change embed 1 * _ = _
    rw [map_one, one_mul]
  have sum : HasSum (fun t : ℕ × ℕ => embed α ^ (p ^ t.1 * q ^ t.2)) (v ()) := by
    have h := (inj.hasSum_iff fun n hn => off n hn).mpr (hv ())
    convert h using 1
    funext t
    exact (on t).symm
  exact ⟨sum.summable.norm, by rw [sum.tsum_eq]; exact tr⟩

end TwoPrimes

/-- **After Theorem 2.8**: `∑_{a,c ≥ 0} (2/3)^{2^a 3^c}` is transcendental. Uses: none. -/
theorem powers_two_three : Transcendental K (∑' t : ℕ × ℕ, (2 / 3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2)) := by
  have e : embed (2 / 3) = (2 / 3 : ℂ) := by rw [map_div₀, map_ofNat, map_ofNat]
  have h : InDisc (2 / 3 : K) := by
    refine ⟨by norm_num, ?_⟩
    rw [e, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  have := (two_prime_powers Nat.prime_two Nat.prime_three (by decide) h).2
  rwa [e] at this

/-- **After Theorem 2.8**: `G(2/3)` is transcendental, for `G(0) = 0`, `G(z) = z + G(z²) + G(z³)`.
Uses: none. -/
theorem pascal_at_two_thirds {G : Series} (zero : PowerSeries.constantCoeff G = 0)
    (eq : G = PowerSeries.X + V 2 G + V 3 G) :
    Summable (fun n => ‖embed (PowerSeries.coeff n G) * (2 / 3 : ℂ) ^ n‖) ∧
      Transcendental K (∑' n, embed (PowerSeries.coeff n G) * (2 / 3 : ℂ) ^ n) := by
  have e : embed (2 / 3) = (2 / 3 : ℂ) := by rw [map_div₀, map_ofNat, map_ofNat]
  have lt : ‖(2 / 3 : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  refine ⟨PrincipalNotation.pascal_converges zero eq _ lt, ?_⟩
  have h := (PrincipalNotation.pascalValues zero eq (α := 2 / 3) (by norm_num)
    (by rw [e]; exact lt)).1.transcendental 0
  rw [← e]
  exact h

end CandidateI.Printed
