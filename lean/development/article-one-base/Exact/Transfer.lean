import Exact.Gap

/-! A finite criterion for the arithmetic step in §8.1. The input is an
auxiliary polynomial with a collision identity before evaluation. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {ι : Type}

theorem seriesSub {f g : Series} {z u v : ℂ}
    (a : HasSum (term f z) u) (b : HasSum (term g z) v) :
    HasSum (term (f-g) z) (u-v) := by
  apply (a.sub b).congr_fun
  intro i
  simp [term,sub_mul]

theorem evaluatePolynomial {f : ι → Series} {α : K} {y : ι → ℂ}
    (h : ∀ i, HasSum (term (f i) (embed α)) (y i)) (P : MvPolynomial ι K) :
    HasSum (term (aeval f P) (embed α)) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    have s := polynomialSum (Polynomial.C a) α
    rw [Polynomial.coe_C,Polynomial.eval_C] at s
    exact s
  | add p q hp hq =>
    rw [map_add,map_add]
    apply (hp.add hq).congr_fun
    intro i
    simp [term,add_mul]
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    exact productSum hp (h i)

def formalInputs (f τ : ι → Series) : Option ι → Series
  | none => PowerSeries.X
  | some i => f i - τ i

def specialInputs (α : K) (v : ι → K) : Option ι → MvPolynomial ι K
  | none => C α
  | some i => X i - C (v i)

theorem translatedSum {f τ : ι → Series} {v : ι → K} {α : K} {y : ι → ℂ}
    (h : Values f α y) (prefixSum : Values τ α (embed ∘ v)) (P : MvPolynomial (Option ι) K) :
    HasSum (term (aeval (formalInputs f τ) P) (embed α))
      (aeval y (bind₁ (specialInputs α v) P)) := by
  rw [aeval_bind₁]
  apply evaluatePolynomial
  intro i
  cases i with
  | none =>
    rw [specialInputs,aeval_C,formalInputs]
    simpa only [Polynomial.coe_X,Polynomial.eval_X] using polynomialSum Polynomial.X α
  | some i =>
    rw [formalInputs,specialInputs,map_sub,aeval_X,aeval_C]
    exact seriesSub (h i) (prefixSum i)

theorem collisionSum {f τ : ι → Series} {v : ι → K} {α : K} {y : ι → ℂ}
    (h : Values f α y) (pre : Values τ α (embed ∘ v))
    {R V : MvPolynomial ι K} {P : MvPolynomial (Option ι) K} {Q : K} (hq : Q ≠ 0)
    (collision : C Q * bind₁ (specialInputs α v) P = R * V)
    (rel : aeval y R = 0) :
    HasSum (term (aeval (formalInputs f τ) P) (embed α)) 0 := by
  have eq := congrArg (aeval y) collision
  rw [map_mul,map_mul,aeval_C,rel,zero_mul] at eq
  have zero := (mul_eq_zero.mp eq).resolve_left ((_root_.map_ne_zero embed).mpr hq)
  rw [← zero]
  exact translatedSum h pre P

def SeparatedThrough (U : Series) (L G : ℕ) :=
  ∀ i j : ℕ, i < j → j ≤ L → PowerSeries.coeff i U ≠ 0 →
    PowerSeries.coeff j U ≠ 0 → i+G < j

/-- All data refer to a single P, at the same embedding and scale. -/
structure Witness (f : ι → Series) (α : K) (R : MvPolynomial ι K) where
  τ : ι → Series
  v : ι → K
  pre : Values τ α (embed ∘ v)
  P : MvPolynomial (Option ι) K
  nonzero : P ≠ 0
  V : MvPolynomial ι K
  Q : K
  hq : Q ≠ 0
  collision : C Q * bind₁ (specialInputs α v) P = R * V
  w : ℕ
  L : ℕ
  G : ℕ
  k : ℕ
  major : ℝ
  D : ℝ
  nonneg : 0 ≤ major
  dpos : 0 ≤ D
  order : w+G ≤ L
  initial : ∀ i < w, PowerSeries.coeff i (aeval (formalInputs f τ) P) = 0
  lower : 1 ≤ ‖component (aeval (formalInputs f τ) P) w‖*D
  growth : ∀ i : ℕ, ‖component (aeval (formalInputs f τ) P) i‖ ≤ major*((i:ℝ)+1)^k
  sep : SeparatedThrough (aeval (formalInputs f τ) P) L G
  room : major*((w:ℝ)+G+2)^k * ‖embed α‖^(G+1) * tailConstant (embed α) k * D < 1

theorem transfer {f : ι → Series} {α : K} {y : ι → ℂ}
    (ha : InDisc α) (h : Values f α y)
    (aux : ∀ R : MvPolynomial ι K, R ≠ 0 → Nonempty (Witness f α R)) :
    AlgebraicIndependent K y := by
  apply algebraicIndependent_iff.mpr
  intro R rel
  by_contra ne
  obtain ⟨a⟩ := aux R ne
  apply separatedNonzero ((_root_.map_ne_zero embed).mpr ha.1) ha.2 a.nonneg a.dpos a.growth
    _ a.lower a.room (collisionSum h a.pre a.hq a.collision rel)
  intro i hi he
  by_cases lt : i < a.w
  · exact a.initial i lt
  have nz : PowerSeries.coeff a.w (aeval (formalInputs f a.τ) a.P) ≠ 0 := by
    intro e
    have := a.lower
    norm_num [component,e] at this
  by_contra u
  have := a.order
  have := a.sep a.w i (by omega) (by omega) nz u
  omega

theorem independentOfAuxiliaries {S : Alphabet} {α : K} (ha : InDisc α)
    (aux : ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
      LinearIndependent K (cl ∘ f) →
      ∀ R : MvPolynomial I K, R ≠ 0 → Nonempty (Witness f α R)) :
    IndependentAt S α := by
  intro I _ f hf li y h
  exact transfer ha h (aux I f hf li)
end ArticleI
