import CandidateII.Zeros.DeepIndependence
import Core.Value231

/-!
# The setting of Section 6 of Article II

`Equation K q m M` is the equation `F = g + ∑_{d ∈ 𝒜} a_d(z) F(z^{qd})` of Section 6: a finite set `𝒜` of
positive integers prime to `q` with least element `m` and greatest element `M`, `m < M`, polynomial weights
with `a_m a_M ≠ 0`, and a rational input `g` regular in the open unit disc. A *point* is `x ∈ K` with
`0 < |x| < 1` (`II222.disk`). `jets F y j` is the number `(θ^j F)(y)`.

* `DeepValues`, `DeepJets`: deep independence for values and for all orders.
* `Equation.system`: the same equation as a `II222.System`, the form used by `Core` for Corollaries 6.3
  and 6.4.
* `ofMain`: the equations of the Main Theorem under (R1)-(R3), with deep independence for all orders, when the weight of the
  greatest letter is not zero. `MainSetting.lean` discards the zero weights and removes this condition.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II230 Filter

/-- A positive power of a point of the punctured disc lies in the punctured disc. -/
theorem disk_pow {K : Type} [Field K] [Algebra K ℂ] {x : K} (hx : disk x) (n : ℕ) (hn : 0 < n) : disk (x ^ n) := by
  constructor
  · rw [map_pow, norm_pow]
    exact pow_pos hx.1 _
  · rw [map_pow, norm_pow]
    exact pow_lt_one₀ hx.1.le hx.2 hn.ne'

/-- The equation of Section 6, `F = g + ∑_{d ∈ 𝒜} a_d(z) F(z^{qd})`. `a.S` is `𝒜`, `a.A d` is `a_d`, `f` is the series
of `F` and `b` that of `g = P.1/P.2`. -/
structure Equation (K : Type) [Field K] [CharZero K] [Algebra K ℂ] (q m M : ℕ) where
  /-- the letters `𝒜`, all prime to `q`, with least element `m` and greatest element `M`, and the weights -/
  a : Alphabet K q m M
  two_le : 2 ≤ q
  lt : m < M
  lo_ne : a.A m ≠ 0
  hi_ne : a.A M ≠ 0
  /-- numerator and denominator of the input -/
  P : Polynomial K × Polynomial K
  f : PowerSeries K
  b : PowerSeries K
  eq : f = b + ∑ d ∈ a.S, (a.A d).toPowerSeries * II230.sub (q * d) f
  rat : b * P.2.toPowerSeries = P.1.toPowerSeries
  reg : ∀ z : K, ‖algebraMap K ℂ z‖ < 1 → P.2.eval z ≠ 0

section
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q m M : ℕ}

/-- Deep independence for values: at every point `x` the family `F(x^{q^i n})`, `(n,q) = 1`, is algebraically
independent for all large `i`. -/
def DeepValues (e : Equation K q m M) : Prop :=
  ∀ x : K, disk x → ∀ᶠ h : ℕ in atTop, AlgebraicIndependent K
    (fun n : Lab q => jets e.f (x ^ (q ^ h * n.val)) 0)

/-- Deep independence for all orders of differentiation in the argument. -/
def DeepJets (e : Equation K q m M) : Prop :=
  ∀ x : K, disk x → ∀ᶠ h : ℕ in atTop, AlgebraicIndependent K
    (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2)

theorem DeepJets.values {e : Equation K q m M} (h : DeepJets e) : DeepValues e := by
  intro x hx
  filter_upwards [h x hx] with i hi
  exact hi.comp (fun n : Lab q => ((n, 0) : Obs q)) (fun a b hab => congrArg Prod.fst hab)

/-- The equation as a system of `Core/Deep222.lean`. -/
def Equation.system (e : Equation K q m M) (deep : DeepJets e) : System K q where
  hq := e.two_le
  S := e.a.S.subtype (fun n => 0 < n ∧ n.Coprime q)
  A d := e.a.A d.val
  P := e.P
  f := e.f
  b := e.b
  eq := by
    have pos : ∀ d ∈ e.a.S, 0 < d ∧ d.Coprime q :=
      fun d hd => ⟨e.a.pm.trans_le (e.a.bounds d hd).1, e.a.cop d hd⟩
    refine e.eq.trans (congrArg _ ?_)
    rw [← Finset.sum_subtype_of_mem (p := fun n : ℕ => 0 < n ∧ n.Coprime q)
      (fun d => (e.a.A d).toPowerSeries * II230.sub (q * d) e.f) pos]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hd : q * d.val ≠ 0 := (Nat.mul_pos e.a.pq d.property.1).ne'
    simp only [series, II230.sub, dite_eq_left hd]
  rat := e.rat
  reg := e.reg
  deep := deep

theorem Equation.mem_system (e : Equation K q m M) (deep : DeepJets e) (d : Lab q) :
    d ∈ (e.system deep).S ↔ d.val ∈ e.a.S := by
  simp [Equation.system]

end

section Main
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
  {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

/-- The letters of the equation (1.2) as an alphabet of Section 6: the least letter is `1`. -/
def mainAlphabet (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G) (c : I) (x : K × K) :
    Alphabet K q 1 ((alphabet t c).sup id) where
  S := alphabet t c
  A d := weight t c x d
  pq := by omega
  pm := one_pos
  lo := by simp [alphabet]
  hi := by
    have ne : (alphabet t c).Nonempty := ⟨1, by simp [alphabet]⟩
    obtain ⟨d, hd, e⟩ := Finset.exists_mem_eq_sup _ ne id
    rw [e]
    exact hd
  bounds d hd := ⟨(letter_prop t c hq hqℓ d hd).1, Finset.le_sup (f := id) hd⟩
  cop d hd := (letter_prop t c hq hqℓ d hd).2

/-- The equation (1.2) at a node, as an equation of Section 6, when the weights `a_1` and `a_M` of the least and
the greatest letters are not zero. The article discards the letters of weight zero first. `ofMainActive` in `MainSetting.lean` does
this, and under (R1) at a permitted node it needs no condition on the weights. -/
def ofMain (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G) (c : I) (x : K × K) (g : G c)
    (F : Germ K) (sol : solves t c x g F) (lo : weight t c x 1 ≠ 0)
    (hi : weight t c x ((alphabet t c).sup id) ≠ 0) : Equation K q 1 ((alphabet t c).sup id) where
  a := mainAlphabet hq hqℓ t c x
  two_le := hq
  lt := lt_of_lt_of_le (Fact.out : ℓ.Prime).one_lt
    (Finset.le_sup (f := id) (by simp [alphabet] : ℓ ∈ alphabet t c))
  lo_ne := lo
  hi_ne := hi
  P := (liftP K (t.p c g), (1 - Polynomial.X ^ t.a c g) ^ t.b c g)
  f := hassePair 0 0 F
  b := II107.input t K c g
  eq := by
    refine (formal_equation t c x g hq hqℓ sol).trans (congrArg _ ?_)
    change _ = ∑ d ∈ alphabet t c, (weight t c x d).toPowerSeries * II230.sub (q * d) (hassePair 0 0 F)
    rw [letters, ← Finset.sum_subtype_of_mem (p := fun n : ℕ => 0 < n ∧ n.Coprime q)
      (fun d => (weight t c x d).toPowerSeries * II230.sub (q * d) (hassePair 0 0 F))
      (fun d hd => letter_prop t c hq hqℓ d hd)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hd : q * d.val ≠ 0 := (Nat.mul_pos (by omega) d.property.1).ne'
    simp only [series, II230.sub, dite_eq_left hd]
  rat := input_mul t c g
  reg := denominator_ne_zero t c g

/-- Deep independence for all orders holds for the equations of the Main Theorem under (R1)-(R3).

Uses: OpenAI library (through Theorem A.1). -/
theorem ofMain_deep (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (t : Data ℓ q I G)
    (residual : tests (AlgebraicClosure (ZMod ℓ)) t) (j : K →+* PadicAlgCl ℓ) (c : I) (x : K × K)
    (permitted : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) (g : G c) (F : Germ K) (sol : solves t c x g F)
    (lo : weight t c x 1 ≠ 0) (hi : weight t c x ((alphabet t c).sup id) ≠ 0) :
    DeepJets (ofMain hq hqℓ t c x g F sol lo hi) :=
  fun α hα => deep_independence hq hqℓ t residual j c x permitted g sol α hα

end Main

end CandidateII.Zeros
