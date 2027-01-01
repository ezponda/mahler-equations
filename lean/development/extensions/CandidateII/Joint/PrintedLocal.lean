import CandidateII.Mixed.JointActual
import Core.Generic241
import Core.Full174

/-!
# The local conditions (K1)--(K3) as printed, and the independence statements under them

Article II, Proposition 2.1 states the local conditions with the order at zero of the fixed
algebraic closure `𝓛` of `C((x))`; Proposition 3.5, Lemma 3.9, Corollary 3.12 and Lemma 5.11 assume
"(K1)--(K3), with `a, b` nonzero and `d_0` nonzero on parameter chains of length greater than one".
The stable proofs use the condition `II150.Local21`, which asks for `d_0 ≠ 0` at every site and
restates (K3) for solutions given by power series without constant term.

* `ExtendsOrder ν`: the valuation `ν` of `E C` (the field `𝓛`) extends the order at zero of `C[[x]]`.
  Such a valuation exists (`exists_extendsOrder`).
* `PrintedK t w ν`: (K1), (K2), (K3) as printed, with positive order read through `ν`.
* `PrintedK.shift_ne_zero`: (K2) at a site forces `d_0 ≠ 0` there (`u = v_0 = 0` solves the pair
  when `d_0 = 0`), for chains of length one as well.
* `PrintedK.local21`, `local21_iff`: for `a, b ≠ 0` the printed conditions and `Local21` are
  equivalent. So the two formulations of the hypotheses agree.
* `witt_coordinates_independent` (Proposition 3.5), `scalar_coordinates_independent` (Lemma 3.9),
  `contact_in_characteristic_zero` (Corollary 3.12, empty list included): the printed statements
  under the printed hypotheses.
* `ghost_example` (Corollary 3.12, proof): the primitive polynomial in formal ghosts whose
  substitution is `ℓ^(ℓ+1) Z_2`.

None of these takes a result of the literature as a hypothesis. `contact_in_characteristic_zero`
uses the library of OpenAI, through the multiplicity estimate (Theorem A.1); the others do not.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint

open II105 II106 II107 II108 II119 II150 II153 II155 II157 II232 II236 II237
open scoped Classical

section Order
variable {C : Type} [Field C] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- `ν` is a valuation of the algebraic closure `E C` of `C((x))` extending the order at zero:
power series are integral and `x` has value less than one (multiplicative notation; positive order
at zero is `ν f < 1`, and `f = 0` is included, as in the convention `ord 0 = ∞`). -/
structure ExtendsOrder (ν : Valuation (E C) Γ) : Prop where
  integral : ∀ y : PowerSeries C, ν (ps C y) ≤ 1
  small : ν (ps C PowerSeries.X) < 1

/-- The order at zero extends to the algebraic closure of `C((x))`. -/
theorem exists_extendsOrder (C : Type) [Field C] :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (ν : Valuation (E C) Γ),
      ExtendsOrder ν := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (ps C)
  refine ⟨A.ValueGroup, inferInstance, A.valuation, ⟨fun y => ?_, ?_⟩⟩
  · exact (A.valuation_le_one_iff _).mpr (h y)
  · refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr (h _)) fun e => ?_
    have u : IsUnit ((ps C).codRestrict A.toSubring h PowerSeries.X) :=
      (A.valuation_eq_one_iff ⟨ps C PowerSeries.X, h _⟩).mpr e
    exact PowerSeries.X_prime.not_isUnit (hl.map_nonunit _ u)

variable {ν : Valuation (E C) Γ}

theorem ExtendsOrder.lt_one (hν : ExtendsOrder ν) {y : PowerSeries C}
    (h : PowerSeries.coeff 0 y = 0) : ν (ps C y) < 1 := by
  obtain ⟨z, rfl⟩ := PowerSeries.X_dvd_iff.mpr
    ((PowerSeries.coeff_zero_eq_constantCoeff_apply y).symm.trans h)
  rw [map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hν.integral z)) hν.small

theorem ExtendsOrder.constant (hν : ExtendsOrder ν) {c : C} (hc : c ≠ 0) :
    ν (ps C (PowerSeries.C c)) = 1 := by
  refine le_antisymm (hν.integral _) ?_
  have h : ν (ps C (PowerSeries.C c)) * ν (ps C (PowerSeries.C c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
  calc (1 : Γ) = ν (ps C (PowerSeries.C c)) * ν (ps C (PowerSeries.C c⁻¹)) := h.symm
    _ ≤ ν (ps C (PowerSeries.C c)) := mul_le_of_le_one_right' (hν.integral _)

end Order

section Conditions
variable {I : Type} {G : I → Type} {l q : ℕ} {C : Type} [Field C]
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- **Article II, Proposition 2.1, conditions (K1)--(K3) as printed**, at all sites. `O C` is the
field `Ω`, `w.world.σ` the automorphism `σ`, `weightAt w.world m P` the value `P̄(x^m)`, and `ν` the
extension of the order at zero to `E C`, the field `𝓛`. -/
structure PrintedK (t : Data l q I G) (w : Setup C q) (ν : Valuation (E C) Γ) : Prop where
  K1 : ∀ i m k n, valid l q m → valid l q n → ∀ f : O C, f ≠ 0 → ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ,
    w.world.σ f / f =
      w.world.c γ * (weightAt w.world m (t.A i) ^ r / weightAt w.world n (t.A k) ^ s) →
    r = s ∧ (0 < r → (i, m) = (k, n))
  K2 : ∀ i m, valid l q m →
    (¬ ∃ u v : O C,
      w.world.σ u - u = weightAt w.world m (t.D i) / weightAt w.world m (t.A i) ∧
      w.world.σ v - weightAt w.world m (t.A i) ^ (l - 1) * v =
        weightAt w.world m (t.B i) / weightAt w.world m (t.A i) * (u - (w.world.σ u) ^ l)) ∧
    ∀ n : Fin l, ¬ ∃ f : O C, (q : O C) * w.world.σ f - f =
      (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.world.c (w.world.x ^ m) /
        weightAt w.world m (t.A i) + n.val
  K3 : ∀ i m, valid l q m → ∀ (S : Finset (G i)) (r : G i → C), (∃ g ∈ S, r g ≠ 0) →
    ¬ ∃ f : O C, ν (inc C f) < 1 ∧ f =
      (∑ g ∈ S, w.world.c (r g) * weightAt w.world m (t.p i g) /
        (1 - (w.world.x ^ m) ^ (t.a i g)) ^ (t.b i g)) +
      weightAt w.world m (t.A i) * w.world.σ f + weightAt w.world m (t.B i) * (w.world.σ f) ^ l

/-- `a = Ā_c(x^m)` and `b = B̄_c(x^m)` are nonzero at every site. -/
def WeightsNonzero (t : Data l q I G) (w : Setup C q) : Prop :=
  ∀ i m, valid l q m → weightAt w.world m (t.A i) ≠ 0 ∧ weightAt w.world m (t.B i) ≠ 0

/-- `d_0 = D̄_c(x^m)` is nonzero at every site of the blocks in `long` (the blocks whose parameter
chain has length greater than one). -/
def ShiftNonzeroOn (t : Data l q I G) (w : Setup C q) (long : I → Prop) : Prop :=
  ∀ i m, valid l q m → long i → weightAt w.world m (t.D i) ≠ 0

variable {t : Data l q I G} {w : Setup C q} {ν : Valuation (E C) Γ} [hp : Fact l.Prime] [CharP C l]

/-- The pair of (K2) has no solution only if `d_0 ≠ 0`. -/
theorem PrintedK.shift_ne_zero (H : PrintedK t w ν) (i : I) {m : ℕ} (hm : valid l q m) :
    weightAt w.world m (t.D i) ≠ 0 := by
  have : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c, CharP.cast_eq_zero, map_zero])
  exact II241.forced w.world.σ _ _ _ (H.K2 i m hm).1

/-- The printed conditions give the condition used in the proofs. -/
theorem PrintedK.local21 (H : PrintedK t w ν) (hν : ExtendsOrder ν) (hab : WeightsNonzero t w) :
    Local21 t w.world := by
  refine ⟨rfl, fun i m hm => ⟨(hab i m hm).1, (hab i m hm).2, H.shift_ne_zero i hm⟩, H.K1,
    fun i m hm => ⟨(H.K2 i m hm).1, (H.K2 i m hm).2, ?_⟩⟩
  rintro S r nz ⟨f, ⟨y, y0, hy⟩, hf⟩
  refine H.K3 i m hm S r nz ⟨f, ?_, hf⟩
  have e : inc C f = ps C y := hy
  rw [e]
  exact hν.lt_one y0

variable [IsAlgClosed C]

/-- For every extension `ν` of the order at zero, `Local21` is the conjunction of the printed
conditions and `a, b ≠ 0`. -/
theorem local21_iff (hν : ExtendsOrder ν) (cop : Nat.Coprime q l) :
    Local21 t w.world ↔ WeightsNonzero t w ∧ PrintedK t w ν := by
  refine ⟨fun loc => ⟨fun i m hm => ⟨(loc.2.1 i m hm).1, (loc.2.1 i m hm).2.1⟩, loc.2.2.1,
    fun i m hm => ⟨(loc.2.2.2 i m hm).1, (loc.2.2.2 i m hm).2.1⟩, ?_⟩,
    fun h => h.2.local21 hν h.1⟩
  intro i m hm S r nz
  refine II174.fullK3 t w cop (II209.reverseTests t w loc cop) (ν.comap (inc C)) ?_ ?_ i m hm S r nz
  · intro c hc
    have e : inc C (w.world.c c) = ps C (PowerSeries.C c) := (w.world.atC c).symm
    change ν (inc C (w.world.c c)) = 1
    rw [e, hν.constant hc]
  · have e : inc C w.world.x = ps C PowerSeries.X := w.world.atX.symm
    change ν (inc C w.world.x) < 1
    rw [e]
    exact hν.small

/-- **Article II, Proposition 2.1.** The tests (R1)--(R3) with the standing condition
`Ā_c B̄_c D̄_c ≠ 0` give the printed local conditions. -/
theorem printedK_of_tests (hν : ExtendsOrder ν) (cop : Nat.Coprime q l) (test : tests C t) :
    WeightsNonzero t w ∧ PrintedK t w ν :=
  (local21_iff hν cop).mp (II174.prop21 t w.a.pos cop test w)

end Conditions

section Independence
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}
    {C S : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]
    [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C] [Fintype S]
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- **Article II, Proposition 3.5 (`norm:fiber`).** Assume (K1)--(K3) at all sites, with `a, b ≠ 0`,
and `d_0 ≠ 0` on the blocks whose parameter chain is longer than one. `S` is any finite list of
distinct triples (block and input `b s`, site `x s`, order `k s` of the argument derivative) with a
Witt length `n s`; `P s, Q s` are the monic polynomials of the two node algebras (`P s` with unit
constant term, `Q s` reducing to a power of the variable), one pair for each member of the list, and
`Z s` is the coefficient rectangle of the block. All reduced Witt coordinates
`(F (z ↦ Z(z^{x}))).coeff ν`, `ν < n s`, are algebraically independent over `Ω`.

Difference: stronger than the print. The polynomials `P, Q` may vary with the member of the list and
the lengths `n` are arbitrary. The hypothesis on `d_0` is as printed; it is implied by (K2)
(`PrintedK.shift_ne_zero`) and is not used. Uses: none. -/
theorem witt_coordinates_independent (w : Setup C q) {ν : Valuation (E C) Γ} (hν : ExtendsOrder ν)
    (cop : q.Coprime l) (hab : WeightsNonzero t w) (long : I → Prop)
    (_hd : ShiftNonzeroOn t w long) (H : PrintedK t w ν)
    (b : S → Σ i, G i) (x k n : S → ℕ) (h : ∀ i, valid l q (x i))
    (inj : Function.Injective (fun i => (b i, x i, k i)))
    (P Q : S → Polynomial (base l j)) (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic)
    (p0 : ∀ i, 0 < (P i).natDegree) (q0 : ∀ i, 0 < (Q i).natDegree)
    (unit : ∀ i, IsUnit ((P i).coeff 0))
    (nil : ∀ i, (Q i).map (residue l j) = Polynomial.X ^ (Q i).natDegree)
    (Z : ∀ i, Rect (P i) (Q i) → PowerSeries (base l j))
    (sz : ∀ i, col j (P i) (Q i) t (b i).1 (b i).2 w.a.pos (Z i)) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc
      (II232.read (fun z : Σ i, Rect (P i) (Q i) => n z.1)
        (fun z => F j w.world (obs _ (h z.1).1 (k z.1) (Z z.1 z.2))))) :=
  II241.generic w (H.local21 hν hab) cop b x k n h inj P Q p s p0 q0 unit nil Z sz

/-- **Article II, Lemma 3.9 (`norm:scalargen`).** The case of argument order zero, all Witt levels
included; hypotheses as printed. Same remarks as for `witt_coordinates_independent`. -/
theorem scalar_coordinates_independent (w : Setup C q) {ν : Valuation (E C) Γ}
    (hν : ExtendsOrder ν) (cop : q.Coprime l) (hab : WeightsNonzero t w) (long : I → Prop)
    (_hd : ShiftNonzeroOn t w long) (H : PrintedK t w ν)
    (b : S → Σ i, G i) (x n : S → ℕ) (h : ∀ i, valid l q (x i))
    (inj : Function.Injective (fun i => (b i, x i)))
    (P Q : S → Polynomial (base l j)) (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic)
    (p0 : ∀ i, 0 < (P i).natDegree) (q0 : ∀ i, 0 < (Q i).natDegree)
    (unit : ∀ i, IsUnit ((P i).coeff 0))
    (nil : ∀ i, (Q i).map (residue l j) = Polynomial.X ^ (Q i).natDegree)
    (Z : ∀ i, Rect (P i) (Q i) → PowerSeries (base l j))
    (sz : ∀ i, col j (P i) (Q i) t (b i).1 (b i).2 w.a.pos (Z i)) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc
      (II232.read (fun z : Σ i, Rect (P i) (Q i) => n z.1)
        (fun z => F j w.world (obs _ (h z.1).1 0 (Z z.1 z.2))))) :=
  II241.scalar w (H.local21 hν hab) cop b x n h inj P Q p s p0 q0 unit nil Z sz

end Independence

section Contact

/-- The contact bound of Corollary 3.12 with the empty list allowed: one real polynomial `B` in the
number of labels, the logarithm of a bound `L` for the labels and `log D` such that every nonzero
polynomial of total degree at most `D ≥ 2` in `x` and finitely many distinct members of the family
has finite order `w₀` at zero on the family, with `log(2 + w₀) ≤ B`. -/
def ContactBound {k U : Type} [Field k] (labels : U → ℕ) (Z : U → PowerSeries k) : Prop :=
  ∃ B : MvPolynomial (Fin 3) ℝ, ∀ (m D L : ℕ) (emb : Fin m ↪ U), 2 ≤ D →
    (∀ i, labels (emb i) ≤ L) → ∀ P : MvPolynomial (Option (Fin m)) k, P ≠ 0 →
    P.totalDegree ≤ D → finiteOrderLE (germ (Z ∘ emb) P)
      (MvPolynomial.eval (fun j => ![((Finset.univ.image (labels ∘ emb)).card : ℝ),
        Real.log L, Real.log D] j) B)

theorem log_two_add_le {n D : ℕ} (hn : n ≤ D) (hD : 2 ≤ D) :
    Real.log (2 + n) ≤ 1 + Real.log D := by
  have h1 : (n : ℝ) ≤ D := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  calc Real.log (2 + n) ≤ Real.log (2 * D) := by
        apply Real.log_le_log (by positivity)
        linarith
    _ = Real.log 2 + Real.log D := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 1 + Real.log D := by linarith [Real.log_two_lt_d9]

/-- The empty list: a nonzero polynomial in `x` alone has order at most its degree. -/
theorem order_empty {k U : Type} [Field k] (Z : U → PowerSeries k) (emb : Fin 0 ↪ U)
    (P : MvPolynomial (Option (Fin 0)) k) (hP : P ≠ 0) :
    ∃ n ≤ P.totalDegree, PowerSeries.coeff n (germ (Z ∘ emb) P) ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP
  have e : germ (Z ∘ emb) P =
      ∑ r ∈ P.support, PowerSeries.C (P.coeff r) * PowerSeries.X ^ (r none) := by
    rw [germ, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.prod_option]
    simp
  refine ⟨s none, ?_, ?_⟩
  · exact (Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ none)).trans ((Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm.le.trans
        (MvPolynomial.le_totalDegree hs))
  · rw [e, map_sum, Finset.sum_eq_single s]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
      exact MvPolynomial.mem_support_iff.mp hs
    · intro r _ hr
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
      intro h
      refine hr (Finsupp.ext fun i => ?_)
      rcases i with _ | i
      · exact h.symm
      · exact i.elim0
    · exact fun h => absurd hs h

/-- A uniform contact bound for nonempty lists gives one for all lists. -/
theorem contactBound_of_uniform {k U : Type} [Field k] {labels : U → ℕ} {Z : U → PowerSeries k}
    (h : UniformContact labels Z) : ContactBound labels Z := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B ^ 2 + 1 + MvPolynomial.X 2, fun m D L emb hD hL P hP hd => ?_⟩
  have ev : ∀ y : Fin 3 → ℝ, MvPolynomial.eval y (B ^ 2 + 1 + MvPolynomial.X 2) =
      (MvPolynomial.eval y B) ^ 2 + 1 + y 2 := by
    intro y
    simp only [map_add, map_pow, map_one, MvPolynomial.eval_X]
  have hlog : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨n, hn, hne⟩ := order_empty Z emb P hP
    refine ⟨n, hne, (log_two_add_le (hn.trans hd) hD).trans ?_⟩
    rw [ev]
    change 1 + Real.log D ≤ _ + 1 + Real.log D
    linarith [sq_nonneg (MvPolynomial.eval (fun j => ![((Finset.univ.image (labels ∘ emb)).card : ℝ),
        Real.log L, Real.log D] j) B)]
  · obtain ⟨n, hne, hn⟩ := hB m D L emb hm hD hL P hP hd
    refine ⟨n, hne, hn.trans ?_⟩
    rw [ev]
    change _ ≤ _ + 1 + Real.log D
    nlinarith [sq_nonneg (MvPolynomial.eval (fun j => ![((Finset.univ.image (labels ∘ emb)).card : ℝ),
        Real.log L, Real.log D] j) B - 1)]

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- **Article II, Corollary 3.12 (`norm:return`).** Assume (K1)--(K3) at all sites, with `a, b ≠ 0`,
and `d_0 ≠ 0` on the blocks whose parameter chain is longer than one. For a finite set `T` of blocks
with nodes and inputs and a bound `J` for the orders `j + r + s`, the coordinates
`(θ^j F^{[r,s]}_{c,g;v,w})(x^n)`, `gcd(n, q) = 1`, satisfy the contact bound, uniformly over all
finite lists, the empty one included; the polynomial depends on `T` and `J` only.

Difference: none in the hypotheses; the hypothesis on `d_0` is implied by (K2) and is not used.
Uses: OpenAI library (through Theorem A.1). -/
theorem contact_in_characteristic_zero (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (w : Setup C q) {ν : Valuation (E C) Γ} (hν : ExtendsOrder ν) (hab : WeightsNonzero t w)
    (long : I → Prop) (_hd : ShiftNonzeroOn t w long) (H : PrintedK t w ν)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (T : Finset (Σ b : Block N, G b.1)) (J : ℕ) :
    ContactBound (fun u : Window N G q T J => lab u.val) (fun u => series F u.val) :=
  contactBound_of_uniform (II204.cor204 t j N F hq cop
    (II209.reverseTests t w (H.local21 hν hab) cop) w nodes sol T J)

end Contact

section Ghosts
open MvPolynomial

/-- `ℓ^(ℓ-1) (G_2 - G_0^(ℓ^2)) - (G_1 - G_0^ℓ)^ℓ`. -/
def ghostPolynomial (l : ℕ) : MvPolynomial (Fin 3) ℤ :=
  C ((l : ℤ) ^ (l - 1)) * (X 2 - X 0 ^ l ^ 2) - (X 1 - X 0 ^ l) ^ l

/-- **Article II, Corollary 3.12, proof (example).** The polynomial is primitive, and the
substitution of the ghost polynomials `G_i = Σ_k ℓ^k Z_k^(ℓ^(i-k))` gives `ℓ^(ℓ+1) Z_2`. So the
content must be removed after the substitution. -/
theorem ghost_example (l : ℕ) (hl : l.Prime) :
    (∀ c : ℤ, C c ∣ ghostPolynomial l → IsUnit c) ∧
      aeval (fun i : Fin 3 => wittPolynomial l ℤ i.val) (ghostPolynomial l) =
        C ((l : ℤ) ^ (l + 1)) * X 2 := by
  constructor
  · rintro c ⟨Q, hQ⟩
    have h := congrArg (eval ![(0 : ℤ), 1, 0]) hQ
    simp only [ghostPolynomial, map_sub, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_pow hl.ne_zero, zero_pow (pow_ne_zero 2 hl.ne_zero),
      sub_zero, mul_zero, one_pow, zero_sub] at h
    exact isUnit_of_dvd_unit ⟨_, h⟩ (isUnit_one.neg)
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_pos hl.pos).symm⟩
    have e0 : wittPolynomial (n + 1) ℤ 0 = X 0 := wittPolynomial_zero _ _
    have e1 : wittPolynomial (n + 1) ℤ 1 = X 0 ^ (n + 1) + C ((n + 1 : ℕ) : ℤ) * X 1 := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have e2 : wittPolynomial (n + 1) ℤ 2 = X 0 ^ (n + 1) ^ 2 +
        C ((n + 1 : ℕ) : ℤ) * X 1 ^ (n + 1) + C (((n + 1 : ℕ) : ℤ) ^ 2) * X 2 := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp
    simp only [ghostPolynomial, map_sub, map_mul, map_pow, aeval_X, algHom_C, Fin.val_zero,
      Fin.val_one, Fin.val_two, e0, e1, e2, algebraMap_eq, Nat.add_sub_cancel]
    ring

end Ghosts

end CandidateII.Joint
