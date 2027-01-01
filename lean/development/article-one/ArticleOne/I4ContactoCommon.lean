import ArticleOne.I4ContactoMass
open ArticleI Finset PowerSeries
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type}
lemma commonSeed (hs : PrimeSet S) (L : Labels) :
    ∃ c : ℕ, ∀ t : Finset (Expn S), ∃ D : Series, constantCoeff D = 1 ∧
      shortZ (c * ∑ b ∈ t, index S b) D ∧ ∀ b ∈ t, ∀ a : L,
        shortZ (c * ∑ b ∈ t, index S b) (D * V (index S b) (basisSeed a.val)) := by
  choose k pos bd using fun a : L => periodBudget (show basisSeed a.val ∈ seedSpace from seedMem _)
  let m := ∏ a, k a
  have pm : 0 < m := prod_pos fun i _ => pos i
  let c := m*(m+2)
  refine ⟨c,?_⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simp,⟨1,by simp,by simp⟩,by simp⟩
  | @insert b t hb ih =>
    obtain ⟨D,e,s,h⟩ := ih
    let P := periodFactor (m*index S b) m
    have pb := indexPos hs b
    have cost : c*index S b = m*index S b*(m+2) := by unfold c; ring
    have sp : shortZ (c*index S b) P := by
      rw [cost]; exact periodShort (Nat.mul_le_mul_left _ (by omega))
    rw [sum_insert hb,mul_add]
    refine ⟨P*D,?_,shortMul sp s,?_⟩
    · simp [P,periodFactor,e,zero_pow (Nat.mul_pos pm pb).ne']
    intro i hi a
    rcases mem_insert.mp hi with rfl|hi
    · rw [mul_right_comm P D]
      apply shortMul _ s
      rw [cost]
      have dv : k a ∣ m := dvd_prod_of_mem k (mem_univ a)
      exact (bd a m m _ dv (Nat.le_of_dvd pm dv) pb _ pb dvd_rfl).resolve_right pm.ne'
    rw [mul_assoc P D]
    exact shortMul sp (h i hi a)

lemma commonExpression (hs : PrimeSet S) (L : Labels) :
    ∃ c : ℕ, ∀ (t : Finset (Expn S)) (T : ι → L → MvPolynomial S K),
      (∀ i a, (T i a).support ⊆ t) → ∀ {p : ℕ} (g : Rot p),
      ∃ D, clearsAt g (fun i => expression S L (T i)) (c * ∑ b ∈ t, index S b) D := by
  obtain ⟨c,bd⟩ := commonSeed hs L
  refine ⟨c+c,?_⟩
  intro t T sub p g
  obtain ⟨D,e,s,h⟩ := bd t
  have clear (i) : shortZ (c * ∑ b ∈ t, index S b) (D * expression S L (T i)) := by
    rw [expression,Finset.mul_sum _ _ D]
    apply shortSum
    intro a _
    rw [applyOp,Finset.mul_sum _ _ D]
    apply shortSum
    intro b hb
    rw [mul_smul_comm]
    apply finiteShort
    intro j hj
    rw [map_smul,shortVanish (h b (sub i a hb) a) hj,smul_zero]
  rw [add_mul]
  refine ⟨D*rotate g D,?_,shortMul s (smallRot g s),?_⟩
  · intro z
    have := congrArg constantCoeff z
    change constantCoeff (D*rescale _ D) = _ at this
    simp [e] at this
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,e] at this
    exact one_ne_zero this
  intro i
  have rot (w : Series) : rotate g (D*w) = rotate g D * rotate g w :=
    map_mul (rescale (rootVal p g)) _ _
  rw [increment,mul_sub,mul_assoc,← rot,mul_right_comm D (rotate g D)]
  exact smallSub (shortMul s (smallRot g (clear i))) (shortMul (clear i) (smallRot g s))
