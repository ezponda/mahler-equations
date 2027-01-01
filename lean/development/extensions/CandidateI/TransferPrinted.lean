import ArticleOne.I4ContactoEffectiveTransfer
import ArticleOne.I4ContactoTransfer51

/-!
# Lemma 6.2 (`transfer`) with the printed order of constants (round 388, LD)

`I4Contacto.Effective.transfer51` chooses the constant of the margin after `ρ`:
`A = priceRate Z ρ = log Z + ρ`, where `Z ≥ 1` comes from
`I4Contacto.Effective.pointTransfer` and depends only on the list, the field `L` and the
point. The lemma as printed chooses `C` before `ρ, d, J, c₀`.

`transfer_printed` takes `C = log Z + r/2` (`r = -log ‖φ α‖`). Every admissible `ρ`
satisfies `ρ ≤ [L:ℚ] ρ < r/2`, so `priceRate Z ρ ≤ C`, and the printed margin
`[L:ℚ](C+2)δ < ρ c₀` implies the margin of `scaleBudgetOfMargin`. The rest of the proof is
the proof of `transfer51`. `C` depends on `r`, that is on the point and the place, as the
printed `C` (which depends on the field and the point).

`transfer_printed_prefix` does the same for `I4Contacto.transfer51` (the version with
`PrefixData`, cited by the stable map); `transfer_printed` is the version of
`I4Contacto.Effective.transfer51` (cut by complete rows, as in the printed truncation step).
-/

set_option autoImplicit false

open ArticleI Finset Real NumberField MvPolynomial I4Contacto
open scoped Classical

namespace CandidateI.TransferPrinted

noncomputable section

variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

/-- The fraction of conditions `δ = 1 - D_{d-u}/D_d` is nonnegative. -/
theorem frac_nonneg {u d : ℕ} (du : u ≤ d) :
    0 ≤ 1 - (dimAt I (d-u) : ℝ) / dimAt I d := by
  have hpos : (0:ℝ) < dimAt I d := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hle : dimAt I (d-u) ≤ dimAt I d := by
    unfold dimAt
    have e (n : ℕ) : (Fintype.card I + n).choose n = (Fintype.card I + n).choose (Fintype.card I) :=
      (Nat.choose_symm_add).symm
    rw [e, e]
    exact Nat.choose_le_choose _ (by omega)
  rw [sub_nonneg, div_le_one hpos]
  exact_mod_cast hle

/-- **Lemma 6.2 (`transfer`), printed order of constants.** As
`I4Contacto.Effective.transfer51`, with the constant `A` of the margin (the printed `C`)
chosen after the list, the field `L` and the place, and before `ρ`, `d`, `J`, `u` and `c₀`
(`c`). The admissible `ρ` are `0 ≤ ρ` with `[L:ℚ] ρ < r/2` (printed: `0 < eρ < λ/2`). -/
theorem transfer_printed (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) {r : ℝ} (pos : 0 < r)
    (norm : ‖φ α‖ = exp (-r)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, Effective.Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L:ℝ)*ρ < r/2 →
    ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L:ℝ)*(A+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∃ M₁ : ℕ,
        Bound51 L φ y u k C (Effective.Available51 hs a d J M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  obtain ⟨s,t⟩ := Effective.pointTransfer hs sol li φ lt vals a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext
  obtain ⟨ctl,Z,eq,pz,all⟩ := t L sub
  refine ⟨log Z + r/2, add_nonneg (log_nonneg pz) (by linarith), ?_⟩
  intro ρ pr gap d
  obtain ⟨J₀,M₀,j⟩ := all d
  refine ⟨J₀,?_⟩
  intro J hj u du c margin0
  have fr : (1:ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hρ : ρ ≤ r/2 := by nlinarith
  have margin : (Module.finrank ℚ L:ℝ)*(priceRate Z ρ+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d) <
      ρ*c := by
    refine lt_of_le_of_lt ?_ margin0
    apply mul_le_mul_of_nonneg_right _ (frac_nonneg du)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold priceRate
    linarith
  obtain ⟨k,C,pk,pc,m,budget⟩ :=
    Effective.scaleBudgetOfMargin L ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k,C+1,pk,by linarith,M₀+m,?_⟩
  rintro H ⟨M,hm,gh,hi,E,ran,nd,density,⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b,rate⟩ := budget M (by omega) H gh hi E ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C+1 by linarith)) (Nat.cast_nonneg H)))) ((j J hj).2 M (by omega) H R b nz)

/-- **Lemma 6.2 (`transfer`), printed order of constants, `PrefixData` version.** As
`I4Contacto.transfer51`, with the constant `A` of the margin (the printed `C`)
chosen after the list, the field `L` and the place, and before `ρ`, `d`, `J`, `u` and `c₀`
(`c`). The admissible `ρ` are `0 ≤ ρ` with `[L:ℚ] ρ < r/2` (printed: `0 < eρ < λ/2`). -/
theorem transfer_printed_prefix (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) {r : ℝ} (pos : 0 < r)
    (norm : ‖φ α‖ = exp (-r)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L:ℝ)*ρ < r/2 →
    ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L:ℝ)*(A+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∃ M₁ : ℕ,
        Bound51 L φ y u k C (I4Contacto.Available51 hs a d J M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  obtain ⟨s,t⟩ := I4Contacto.pointTransfer hs sol li φ lt vals a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext
  obtain ⟨ctl,Z,eq,pz,all⟩ := t L sub
  refine ⟨log Z + r/2, add_nonneg (log_nonneg pz) (by linarith), ?_⟩
  intro ρ pr gap d
  obtain ⟨J₀,M₀,j⟩ := all d
  refine ⟨J₀,?_⟩
  intro J hj u du c margin0
  have fr : (1:ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hρ : ρ ≤ r/2 := by nlinarith
  have margin : (Module.finrank ℚ L:ℝ)*(priceRate Z ρ+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d) <
      ρ*c := by
    refine lt_of_le_of_lt ?_ margin0
    apply mul_le_mul_of_nonneg_right _ (frac_nonneg du)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold priceRate
    linarith
  obtain ⟨k,C,pk,pc,m,budget⟩ :=
    I4Contacto.scaleBudgetOfMargin L ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k,C+1,pk,by linarith,M₀+m,?_⟩
  rintro H ⟨M,hm,gh,hi,E,ran,nd,density,⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b,rate⟩ := budget M (by omega) H gh hi E ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C+1 by linarith)) (Nat.cast_nonneg H)))) ((j J hj).2 M (by omega) H R b nz)
end

end CandidateI.TransferPrinted
