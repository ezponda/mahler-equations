import Core.Return174
import Core.Cycle175
import Core.HOne175
import Core.Free175
import Core.LevelPole175
namespace II175
open II106 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]

def Easy (C : Type) [Field C] (t : Data l q I G) :=
  (∀ i, red C (t.A i) * red C (t.B i) * red C (t.D i) ≠ 0) ∧
  H1 l q (fun i => red C (t.A i)) ∧
  (∀ i, H2 l q (red C (t.A i)) (red C (t.D i))) ∧ ∀ i, H3 C t i

theorem prop28 (t : Data l q I G) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (e : Easy C t) : tests C t := by
  obtain ⟨a,b⟩ := h1 t e.2.1
  refine ⟨e.1,a,b,fun i => ?_⟩
  have n := e.1 i
  simp only [mul_ne_zero_iff] at n
  have d := h2 hq cop _ (red C (t.B i)) _ n.1.1 n.2 (e.2.2.1 i)
  exact ⟨d.1,d.2,h3 t i hq cop n.1.1 n.1.2 (e.2.2.2 i)⟩

variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem cor29 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t) :
  0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  let V := valAt (q := q) N α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (V 0)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u :=
  II174.main174 t N j α hK hU hL hq cop (prop28 t hq cop e)
end II175
