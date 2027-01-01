import Exact.CharacterProjection
import IntegralBasis

/-! Conductors of shifted integral seed columns. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial DirichletCharacter
variable {M f : ℕ} [NeZero M] [NeZero f]

/-- A positive shift with a factor (p) in the slope factors through
the units at level (f/p). The source column may be an arbitrary
function on the units, extended by zero at nonunits. -/
theorem integralShiftDropsConductor (r : Label) (hr : r.level ∣ M) (hf : f ∣ M)
    {p b : ℕ} (fp : p ∣ f) (pb : p ∣ b) (drop : f/p < r.level)
    (v : (ZMod f)ˣ → K) (c : ℤ) (P : Polynomial ℂ) (k : ℕ) :
    ∑ i : (ZMod M)ˣ, dualWeight (changeLevel hr r.χ) i *
      (Polynomial.C (embed (zeroExtension v ((b : ZMod f)*↑(i.val.val) - (c : ZMod f))))*P).coeff k = 0 := by
  let hd := (Nat.div_dvd_of_dvd fp).trans hf
  have : NeZero (f/p) := ⟨fun e => NeZero.ne M (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
  have eq (i j : (ZMod M)ˣ) (e : ZMod.unitsMap hd i = ZMod.unitsMap hd j) :
      (i.val.val : ℤ) ≡ j.val.val [ZMOD (↑(f/p) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_val,ZMod.natCast_val,← ZMod.unitsMap_val hd,← ZMod.unitsMap_val hd,e]
  have fibres := characterFibre (changeLevel hr r.χ) hd (by
    rw [conductor_changeLevel,(isPrimitive_def _).mp r.primitive]; exact drop)
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
    projectedShift fp pb (fun i : (ZMod M)ˣ => (i.val.val : ℤ))
      (ZMod.unitsMap hd) eq (dualWeight (changeLevel hr r.χ))
      (fun i => by convert! fibres i using 2; congr) c
      (fun t => embed (zeroExtension v (t : ZMod f)))
      (fun u v h => by rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr h]) P k

/-- After interpolation in each residue class, a shifted integral seed
has zero contribution to every target primitive column above the
lowered conductor. -/
theorem projectShiftedIntegralSeed (D : ℕ) (k : Fin (D+1)) (r : Label)
    (hr : r.level ∣ M) (hf : f ∣ M) {p b : ℕ}
    (fp : p ∣ f) (pb : p ∣ b) (drop : f/p < r.level)
    (v : (ZMod f)ˣ → K) (c : ℤ) (P : Polynomial ℂ) (cap : P.natDegree ≤ D)
    (u : (ZMod M)ˣ → Fin (D+1) → ℂ) (l : (ZMod M)ˣ → Fin (D+1) → ℂ)
    (project : ∀ F : (ZMod M)ˣ → Polynomial ℂ, (∀ i, (F i).natDegree ≤ D) →
      ∑ i, ∑ j, l i j * (F i).eval (u i j) =
        ∑ i, dualWeight (changeLevel hr r.χ) i * (F i).coeff k) :
    ∑ i, ∑ j, l i j *
      (embed (zeroExtension v ((b : ZMod f)*↑(i.val.val) - (c : ZMod f))) *
        P.eval (u i j)) = 0 := by
  let F (i : (ZMod M)ˣ) :=
    C (embed (zeroExtension v ((b : ZMod f)*↑(i.val.val) - (c : ZMod f)))) * P
  have bd (i : (ZMod M)ˣ) : (F i).natDegree ≤ D :=
    (natDegree_C_mul_le _ _).trans cap
  simpa only [F,eval_mul,eval_C,mul_assoc] using
    (project F bd).trans (integralShiftDropsConductor r hr hf fp pb drop v c P k)

end ArticleI.Manuscript
