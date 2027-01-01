import WindowIntegralDual
import WindowCharacterProjection

/-! Interpolate once at each residue and then recover the selected
integral seed coordinate. Both steps use the same samples. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial DirichletCharacter

variable {M f : ℕ} [NeZero M] [NeZero f]

/-- At fixed order and conductor one bounded linear combination of
the samples recovers the unshifted integral column. Every shifted
column with strictly smaller available conductor is killed by that
same combination, even when its shift lands on nonunits. -/
theorem boundedIntegralColumnRecovery (hf : f ∣ M) (i : (chosenSeeds f).I)
    (D : ℕ) (k : Fin (D+1)) (δ : ℝ) (δp : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ) (u : (ZMod M)ˣ → Fin (D+1) → ℝ), 1 ≤ U →
      (∀ a j, u a j/U ∈ Set.Icc 1 2) →
      (∀ a j j', j ≠ j' → δ ≤ ‖u a j/U-u a j'/U‖) →
      ∃ l : (ZMod M)ˣ → Fin (D+1) → ℂ,
        (∑ a, ∑ j, ‖l a j‖) ≤ C ∧
        (∀ (i' : (chosenSeeds f).I) (k' : Fin (D+1)) (A : ℂ),
          ∑ a, ∑ j, l a j * (A * embed ((chosenSeeds f).v i' (ZMod.unitsMap hf a)) *
            (u a j : ℂ)^k'.val) = if i' = i ∧ k' = k then A else 0) ∧
        (∀ (g : ℕ) [NeZero g] (hg : g ∣ M), g < f →
          ∀ (v : (ZMod g)ˣ → K) (P : Polynomial ℂ), P.natDegree ≤ D →
            ∑ a, ∑ j, l a j * (embed (v (ZMod.unitsMap hg a)) * P.eval (u a j : ℂ)) = 0) ∧
        ∀ (g : ℕ) [NeZero g], g ∣ M →
          ∀ (p b : ℕ), p ∣ g → p ∣ b → g/p < f →
          ∀ (v : (ZMod g)ˣ → K) (c : ℤ) (P : Polynomial ℂ), P.natDegree ≤ D →
            ∑ a, ∑ j, l a j *
              (embed (zeroExtension v ((b : ZMod g)*↑(a.val.val) - (c : ZMod g))) *
                P.eval (u a j : ℂ)) = 0 := by
  obtain ⟨F,inst,χ,z,primitive,dual⟩ := integralColumnDual hf i
  choose C nn bounded using fun b : F =>
    boundedCharacterProjection D k δ δp (changeLevel hf (χ b))
  refine ⟨∑ b, ‖z b‖*C b,sum_nonneg (fun b _ => mul_nonneg (norm_nonneg _) (nn b)),?_⟩
  intro U u large box sep
  choose l cost project using fun b => bounded b U u large box sep
  let L a j := ∑ b : F, z b*l b a j
  have act (P : (ZMod M)ˣ → Polynomial ℂ) (cap : ∀ a, (P a).natDegree ≤ D) :
      ∑ a, ∑ j, L a j*(P a).eval (u a j : ℂ) =
        ∑ a, (∑ b : F, z b*dualWeight (changeLevel hf (χ b)) a)*(P a).coeff k := by
    simp only [L,sum_mul,mul_assoc]
    simp_rw [sum_comm (s := (univ : Finset (Fin (D+1)))) (t := (univ : Finset F))]
    simp_rw [← mul_sum]
    rw [sum_comm (s := (univ : Finset (ZMod M)ˣ)) (t := (univ : Finset F)),
      sum_comm (s := (univ : Finset (ZMod M)ˣ)) (t := (univ : Finset F))]
    simp_rw [← mul_sum,project _ P cap]
  refine ⟨L,?_,?_,?_,?_⟩
  · simp only [L]
    calc
      _ ≤ ∑ a, ∑ j, ∑ b : F, ‖z b*l b a j‖ :=
        sum_le_sum (fun a _ => sum_le_sum (fun j _ => norm_sum_le _ _))
      _ = ∑ b : F, ‖z b‖*(∑ a, ∑ j, ‖l b a j‖) := by
        simp_rw [norm_mul,sum_comm (s := (univ : Finset (Fin (D+1)))) (t := (univ : Finset F)),
          ← mul_sum]
        rw [sum_comm (s := (univ : Finset (ZMod M)ˣ)) (t := (univ : Finset F))]
        simp_rw [← mul_sum]
      _ ≤ _ := sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (cost b) (norm_nonneg _))
  · intro j k' A
    let P (a : (ZMod M)ˣ) := monomial k'.val (A*embed ((chosenSeeds f).v j (ZMod.unitsMap hf a)))
    have cap (a) : (P a).natDegree ≤ D := (natDegree_monomial_le _).trans (Nat.le_of_lt_succ k'.isLt)
    have eq := act P cap
    simp only [P,eval_monomial,coeff_monomial] at eq
    rw [eq]
    by_cases h : k' = k
    · subst k'
      simp only [eq_self,if_true,and_true]
      simp_rw [mul_left_comm _ A,← mul_sum]
      rw [dual j]
      split <;> simp
    · have hval : k'.val ≠ k.val := fun h' => h (Fin.ext h')
      simp [h,hval]
  · intro g _ hg drop v P cap
    let B (a : (ZMod M)ˣ) := Polynomial.C (embed (v (ZMod.unitsMap hg a)))*P
    have bd (a) : (B a).natDegree ≤ D := (natDegree_C_mul_le _ _).trans cap
    have balance := act B bd
    simp only [B,eval_mul,eval_C,coeff_C_mul] at balance
    rw [balance]
    have kill (r : F) : ∑ a : (ZMod M)ˣ, dualWeight (changeLevel hf (χ r)) a *
        (embed (v (ZMod.unitsMap hg a))*P.coeff k) = 0 := by
      have drop' : g < (changeLevel hf (χ r)).conductor := by
        rwa [conductor_changeLevel,(isPrimitive_def _).mp (primitive r)]
      rw [← sum_fiberwise_of_maps_to (g := ZMod.unitsMap hg) (fun _ _ => mem_univ _)]
      refine sum_eq_zero fun j _ => ?_
      have read (a : (ZMod M)ˣ) (ha : a ∈ univ.filter (fun a => ZMod.unitsMap hg a = j)) :
          dualWeight (changeLevel hf (χ r)) a*(embed (v (ZMod.unitsMap hg a))*P.coeff k) =
          dualWeight (changeLevel hf (χ r)) a*(embed (v j)*P.coeff k) := by
        rw [(mem_filter.mp ha).2]
      rw [sum_congr rfl read,← sum_mul,characterFibre _ hg drop',zero_mul]
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,kill,mul_zero]
    simp
  · intro g _ hg p b hp hb drop v c P cap
    have kill (r : F) :
        ∑ a, ∑ j, l r a j *
          (embed (zeroExtension v ((b : ZMod g)*↑(a.val.val) - (c : ZMod g))) *
            P.eval (u a j : ℂ)) = 0 := by
      let label : Label := ⟨f,NeZero.pos f,χ r,primitive r,k.val⟩
      exact projectShiftedIntegralSeed D k label hf hg hp hb drop v c P cap
        (fun a j => (u a j : ℂ)) (l r) (project r)
    simp only [L,sum_mul,mul_assoc]
    simp_rw [sum_comm (s := (univ : Finset (Fin (D+1)))) (t := (univ : Finset F)),
      ← mul_sum]
    rw [sum_comm (s := (univ : Finset (ZMod M)ˣ)) (t := (univ : Finset F))]
    simp_rw [← mul_sum,kill,mul_zero]
    simp

end ArticleI.Manuscript
