import WindowProjectionBounds
import Exact.CharacterProjection

/-! Composition of the multiplier interpolation with conductor projection. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Polynomial DirichletCharacter
open scoped Classical

variable {M : ℕ} [NeZero M]

/-- Recover a polynomial coefficient followed by the unit-class
character functional. The cost is fixed before the choice of the scale
and sample points. -/
theorem boundedCharacterProjection (D : ℕ) (k : Fin (D+1)) (δ : ℝ)
    (positive : 0 < δ) (χ : DirichletCharacter K M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ) (u : (ZMod M)ˣ → Fin (D+1) → ℝ), 1 ≤ U →
      (∀ a i, u a i/U ∈ Set.Icc 1 2) →
      (∀ a i j, i ≠ j → δ ≤ ‖u a i/U-u a j/U‖) →
      ∃ l : (ZMod M)ˣ → Fin (D+1) → ℂ,
        (∑ a, ∑ i, ‖l a i‖) ≤ C ∧
        ∀ P : (ZMod M)ˣ → Polynomial ℂ, (∀ a, (P a).natDegree ≤ D) →
          ∑ a, ∑ i, l a i * (P a).eval (u a i : ℂ) =
            ∑ a, dualWeight χ a * (P a).coeff k := by
  obtain ⟨B,hB,get⟩ := boundedScaledProjectionWeights D k δ positive
  let total := ∑ a : (ZMod M)ˣ, ‖dualWeight χ a‖
  refine ⟨B*total,by unfold total; positivity,fun U u hU box sep => ?_⟩
  have ex (a : (ZMod M)ˣ) := get U (u a) hU (box a) (sep a)
  choose w hw hm using ex
  let l (a : (ZMod M)ˣ) (i : Fin (D+1)) : ℂ := dualWeight χ a * (w a i : ℂ)
  refine ⟨l,?_,?_⟩
  · simp only [l,norm_mul,Complex.norm_real,← mul_sum]
    rw [mul_comm B total,show total = ∑ a : (ZMod M)ˣ, ‖dualWeight χ a‖ from rfl,sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hw a) (norm_nonneg _)
  · apply interpolateClasses D k (fun a i => (u a i : ℂ)) l (dualWeight χ)
    intro a e he
    have eq := hm a ⟨e,by omega⟩
    have cast : (∑ i, (w a i:ℂ)*(u a i:ℂ)^e) = if e = k.val then 1 else 0 := by
      have step := congrArg Complex.ofReal eq
      by_cases h : e = k.val
      · have hk : (⟨e,by omega⟩ : Fin (D+1)) = k := Fin.ext h
        simpa [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,h,hk] using step
      · have hk : (⟨e,by omega⟩ : Fin (D+1)) ≠ k := fun z => h (congrArg Fin.val z)
        simpa [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,h,hk] using step
    simp_rw [l,mul_assoc,← mul_sum,cast,mul_ite,mul_one,mul_zero]

/-- For a shifted seed the recovery is zero as soon as the reduced
conductor is smaller than the selected primitive conductor. The
interpolation coefficients are fixed independently of the seed. -/
theorem cancelShiftedSeed (D : ℕ) (k : Fin (D+1)) (a r : Label)
    (ha : a.level ∣ M) (hr : r.level ∣ M)
    {p b : ℕ} (fp : p ∣ a.level) (pb : p ∣ b) (drop : a.level/p < r.level)
    (c : ℤ) (P : Polynomial ℂ) (cap : P.natDegree ≤ D)
    (u : (ZMod M)ˣ → Fin (D+1) → ℂ) (l : (ZMod M)ˣ → Fin (D+1) → ℂ)
    (project : ∀ F : (ZMod M)ˣ → Polynomial ℂ, (∀ i, (F i).natDegree ≤ D) →
      ∑ i, ∑ j, l i j * (F i).eval (u i j) =
        ∑ i, dualWeight (changeLevel hr r.χ) i * (F i).coeff k) :
    ∑ i, ∑ j, l i j *
      (embed (a.χ ((b : ZMod a.level)*↑(i.val.val) - (c : ZMod a.level))) *
        P.eval (u i j)) = 0 := by
  let F (i : (ZMod M)ˣ) :=
    C (embed (a.χ ((b : ZMod a.level)*↑(i.val.val) - (c : ZMod a.level)))) * P
  have bd (i : (ZMod M)ˣ) : (F i).natDegree ≤ D := by
    exact (natDegree_C_mul_le _ _).trans cap
  have main := project F bd
  simpa only [F,eval_mul,eval_C] using main.trans (characterDrop a r hr ha fp pb drop c P k)

/-- Unshifted columns give the Kronecker symbols for the Euler order
and the character, with the explicit common normalization. -/
theorem projectUnshiftedSeed (D : ℕ) (k : Fin (D+1))
    (χ ψ : DirichletCharacter K M) (d : Fin (D+1)) (A : ℂ)
    (u : (ZMod M)ˣ → Fin (D+1) → ℂ) (l : (ZMod M)ˣ → Fin (D+1) → ℂ)
    (project : ∀ F : (ZMod M)ˣ → Polynomial ℂ, (∀ i, (F i).natDegree ≤ D) →
      ∑ i, ∑ j, l i j * (F i).eval (u i j) =
        ∑ i, dualWeight χ i * (F i).coeff k) :
    ∑ i, ∑ j, l i j * (A * embed (ψ i) * (u i j)^d.val) =
      if d = k ∧ χ = ψ then A*(Fintype.card (ZMod M)ˣ : ℂ) else 0 := by
  let F (i : (ZMod M)ˣ) := monomial d.val (A*embed (ψ i))
  have bd (i : (ZMod M)ˣ) : (F i).natDegree ≤ D :=
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ d.isLt)
  have main := project F bd
  simp only [F,eval_monomial,coeff_monomial] at main
  rw [main]
  by_cases e : d = k
  · subst d
    simp only [eq_self, if_true, true_and]
    simp_rw [mul_left_comm (dualWeight χ _) A, ← mul_sum]
    rw [dualCharacter]
    split <;> simp
  · have ne : d.val ≠ k.val := fun h => e (Fin.ext h)
    simp [e,ne]

end ArticleI.Manuscript
