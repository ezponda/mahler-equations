import Exact.CharacterProjection

/-! A bounded functional on the original samples in a regular slot.
Its normalization is the fixed size of the unit group. -/
noncomputable section
namespace ArticleI
open DirichletCharacter Finset Polynomial
open scoped Classical
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I]

def extractSlot (x L : (ZMod M)ˣ → I → ℂ) (P : (ZMod M)ˣ → Polynomial ℂ) :=
  ∑ i, ∑ j, L i j * (P i).eval (x i j)

theorem regularExtractor (r : Label) (hr : r.level ∣ M)
    (x : (ZMod M)ˣ → I → ℂ) (inj : ∀ i, Function.Injective (x i))
    {B : ℝ} (pos : 0 ≤ B)
    (sep : ∀ i j k, k ≠ j → (1+‖x i k‖)*‖(x i j-x i k)⁻¹‖ ≤ B) :
    ∃ L : (ZMod M)ˣ → I → ℂ,
      (∀ i j, ‖L i j‖ ≤ ‖dualWeight (changeLevel hr r.χ) i‖ * B^(Fintype.card I-1)) ∧
      (∀ (a : Label) (ha : a.level ∣ M), a.weight < Fintype.card I →
        extractSlot x L (fun i => C (embed ((changeLevel ha a.χ) i))*X^a.weight) =
          if a = r then (Fintype.card (ZMod M)ˣ : ℂ) else 0) ∧
      (∀ (a : Label), a.level ∣ M → ∀ p b : ℕ, p ∣ a.level → p ∣ b → a.level/p < r.level →
        ∀ (c : ℤ) (P : Polynomial ℂ), P.natDegree < Fintype.card I →
        extractSlot x L (fun i => C (embed (a.χ ((b : ZMod a.level)*↑(i.val.val) -
          (c : ZMod a.level)))) * P) = 0) := by
  choose v h e using fun i => coefficientRecovery (inj i) pos (sep i) r.weight
  let L := fun i j => dualWeight (changeLevel hr r.χ) i * v i j
  have act (P : (ZMod M)ˣ → Polynomial ℂ) (hP : ∀ i, (P i).natDegree < Fintype.card I) :
      extractSlot x L P = ∑ i, dualWeight (changeLevel hr r.χ) i * (P i).coeff r.weight := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← e i _ (hP i),Finset.mul_sum]
    simp only [L,mul_assoc]
  refine ⟨L,?_,?_,?_⟩
  · intro i j
    unfold L
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
  · intro a ha degree
    rw [act _ (by intro i;exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simpa using degree))]
    simp only [coeff_C_mul_X_pow]
    by_cases w : a.weight = r.weight
    · simp only [w,ite_true,dualCharacter]
      by_cases t : a = r
      · subst a
        simp
      simp [t,show changeLevel hr r.χ ≠ changeLevel ha a.χ from
        fun g => t (sameLevel a r ha hr w g.symm)]
    simp [Ne.symm w,show a ≠ r from fun g => w (congrArg Label.weight g)]
  intro a ha p b hp hb hlt c P d
  rw [act _ (fun i => (natDegree_C_mul_le _ _).trans_lt d)]
  exact characterDrop a r hr ha hp hb hlt c P r.weight
end ArticleI
