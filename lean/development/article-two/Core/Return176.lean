import Core.Pair176
import Core.Canon176
noncomputable section
namespace II176
open II106 II155
variable {k : Type} [Field k] {l q : ℕ} [Fact l.Prime] [CharP k l] [IsAlgClosed k]
    [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]
    {I : Type} {G : I → Type} (t : Data l q I G) (w : Setup k q)

theorem prop23 (an : ∀ i, red k (t.A i) ≠ 0) (cop : Nat.Coprime q l) :
    (R1 k t ↔ K1 t w) ∧
    (R1 k t ↔ FiniteTest l q (fun i => canon q (divisor t k i))) := by
  have tor (x : kˣ) : 0 < orderOf x := by
    apply orderOf_pos_iff.mpr
    apply finite_powers.mp
    exact finiteOrbit (l := l) x
  refine ⟨iff23 t w an cop, ?_⟩
  rw [← compareIff l q tor]
  have hq := w.a.pos
  have single (i : I) (m : ℕ) (hm : valid l q m) :
      cob q (divA t i m : kˣ → ℚ) ↔ canon q (divisor t k i) = 0 := by
    simpa only [divisor_apply] using canon_one hq cop (divisor t k i) hm
  have pair (i : I) (m : ℕ) (j : I) (n : ℕ) (hm : valid l q m) (hn : valid l q n) (r : ℚ) :=
    canon_pair hq cop (divisor t k i) (divisor t k j) hm hn r
  simp only [divisor_apply] at pair
  constructor
  · intro h
    refine ⟨fun i e => h.1 i 1 (by simp [valid]) ((single i 1 (by simp [valid])).mpr e),?_⟩
    exact fun i m j n hm hn ne r p e => h.2 i m j n hm hn ne r p ((pair i m j n hm hn r).mpr e)
  · intro h
    exact ⟨fun i m hm e => h.1 i ((single i m hm).mp e),
      fun i m j n hm hn ne r p e => h.2 i m j n hm hn ne r p ((pair i m j n hm hn r).mp e)⟩
end II176
