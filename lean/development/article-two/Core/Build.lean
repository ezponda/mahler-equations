import Core.Cost
noncomputable section
namespace II108
open II105 II106 II107 Filter
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable (s : Finset (Good t N α H)) (F : ∀ b : Block N, G b.1 → Germ K)
    (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
def arithmetic (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* K) (a : E),
    ι a = α ∧ ∃ (Y : Zone s → PowerSeries E) (b c : ℕ), 1 ≤ b ∧
      (∀ u, PowerSeries.map ι (Y u) = plain F u.val ∧ controlled b c (Y u)) ∧
      (0 < P.totalDegree → ∃ (D L : ℝ) (r : ℕ), 1 ≤ D ∧ 1 ≤ L ∧
        ∀ᶠ k in atTop, ∃ d : K, d ≠ 0 ∧
        ∀ m, ∃ x : 𝓞 E, ι (x:E) = d * ((tower s act hq hl).push P k).coeff m ∧
          ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ Real.exp (cost D L P.totalDegree r k))

theorem prepare (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K)
    (hn : P ≠ 0) (h : arithmetic s F act hq hl P) : fieldData s F act hq hl P := by
  obtain ⟨E,fe,ne,ι,a,e,Y,b,c,hb,hY,est⟩ := h
  refine ⟨E,fe,ne,ι,a,e,Y,b,c,hb,hY,?_⟩
  by_cases hd : P.totalDegree = 0
  · exact ⟨1,one_pos,Eventually.of_forall (constantCost _ ι P hn hd)⟩
  obtain ⟨D,L,r,hD,hL,cl⟩ := est (Nat.pos_of_ne_zero hd)
  obtain ⟨A,hA,hk⟩ := costBound D L P.totalDegree r hD hL
  refine ⟨A,hA,?_⟩
  filter_upwards [cl,eventually_ge_atTop 1] with k ck gk
  obtain ⟨d,hne,hx⟩ := ck
  refine ⟨d,hne,fun m => ?_⟩
  obtain ⟨x,xe,xh⟩ := hx m
  exact ⟨x,xe,fun τ => (xh τ).trans (Real.exp_le_exp.mpr (hk k gk))⟩

variable [Algebra K ℂ]
theorem buildFrom (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (localData : ∀ H (s : Finset (Good t N α H)), contactFixed s F ∧
      ∀ P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K, P ≠ 0 →
        arithmetic s F act hq hl P) : Build t N α F := by
  intro H V s
  obtain ⟨ct,ar⟩ := localData H s
  refine ⟨tower s act hq hl,step s act hq hl F sol hz,initial s act hq hl,fun P hn => ?_⟩
  exact certify s F act hq hl sol ha hz ct P hn (prepare s F act hq hl P hn (ar P hn))
theorem mainReduction (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [∀ i, Nonempty (G i)] (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) σ s Z,
      ArithmeticCriterion q a σ s Z)
    (data : ∀ (hq : 2 ≤ q) (hl : Nat.Coprime q l) (test : tests C t),
      0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      ∀ perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1,
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) →
      ∀ H (s : Finset (Good t N α H)), contactFixed s F ∧
        ∀ P : MvPolynomial (Fin ((tower s (activeOfTests t j test perm) hq hl).size 0)) K, P ≠ 0 →
          arithmetic s F (activeOfTests t j test perm) hq hl P) :
    Main t N C L j α := by
  apply finish t N C L j α criterion
  intro hq hl test ha hz perm F sol
  exact buildFrom F (activeOfTests t j test perm) hq hl ha hz sol (data hq hl test ha hz perm F sol)
