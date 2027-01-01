import Core.Field
noncomputable section
namespace II108
open II105 II106 II107 Filter
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable (s : Finset (Good t N α H)) (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
def clearing :=
  ∀ (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K), P ≠ 0 → 0 < P.totalDegree →
    ∀ (E : IntermediateField ℚ K) [NumberField E], α ∈ E → includesNodes s E →
      (∀ m, P.coeff m ∈ E) →
      ∃ (D L : ℝ) (r : ℕ), 1 ≤ D ∧ 1 ≤ L ∧
        ∀ᶠ k in atTop, ∃ d : K, d ≠ 0 ∧
          ∀ m, ∃ x : 𝓞 E, E.val (x:E) = d * ((tower s act hq hl).push P k).coeff m ∧
            ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ Real.exp (cost D L P.totalDegree r k)

variable [Algebra.IsAlgebraic ℚ K]
theorem supply (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (paths : PathEstimate t) (cl : clearing s act hq hl)
    (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) (hn : P ≠ 0) :
    arithmetic s F act hq hl P := by
  obtain ⟨E,ne,ha,hx,hp⟩ := fieldFor s P
  obtain ⟨Y,b,c,hb,hY⟩ := model s F hq sol paths E hx
  exact ⟨E,_,ne,E.val.toRingHom,⟨α,ha⟩,rfl,Y,b,c,hb,hY,fun hd => cl P hn hd E ha hx hp⟩

variable [Algebra K ℂ]
theorem reduction (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) σ s Z,
      ArithmeticCriterion q a σ s Z)
    (paths : 2 ≤ q → PathEstimate t)
    (height : ∀ (hq : 2 ≤ q) (hl : Nat.Coprime q l) (act : active t N),
      0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      ∀ H (s : Finset (Good t N α H)), clearing s act hq hl)
    (contact : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) →
      ∀ H (s : Finset (Good t N α H)), contactFixed s F) :
    Main t N C L j α := by
  apply mainReduction C L t N j α criterion
  intro hq hl test ha hz perm F sol H S
  exact ⟨contact hq hl test perm F sol H S,
    supply S _ hq hl F sol (paths hq) (height hq hl _ ha hz H S)⟩
