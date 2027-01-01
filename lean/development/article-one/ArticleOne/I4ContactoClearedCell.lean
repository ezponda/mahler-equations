import ArticleOne.I4ContactoColumnsHouse
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {L : IntermediateField ℚ K} [NumberField L] {E : List ℤ}
    {H d N : ℕ} {A B : ℝ} {a b α : K}

lemma clearedCell (p : 0 ≤ A) (q : 0 ≤ B)
    (x : ScalarHouse L a A) (xa : ScalarHouse L (a*α) A)
    (y : ScalarHouse L b B) (v : I → K) (yv : ∀ i, ScalarHouse L (b*v i) B)
    (range : ∀ j ∈ E, 0 ≤ j ∧ j ≤ H)
    {P : Form I} (h : SmallTerm E 0 d P) :
    IntegralHouse L (C (a^H*b^d)*bind₁ (specialInputs α v) P) (A^H*(2*B)^d) := by
  induction h with
  | start d j c hj size =>
    have le : j ≤ H := by exact_mod_cast (range _ hj).2
    have hc : ScalarHouse L (c:K) 1 := by
      refine ⟨c,map_intCast L.val c,isIntegral_intCast _,?_⟩
      intro σ
      rw [map_intCast,Complex.norm_intCast]
      rw [pow_zero] at size
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast size
    have m := (((x.pow (H-j)).mul (xa.pow j) (by positivity)).mul (y.pow d) (by positivity)).mul hc
      (by positivity)
    rw [mul_one,← pow_add,Nat.sub_add_cancel le,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel le] at m
    rw [map_mul (bind₁ _),map_pow (bind₁ _),bind₁_C_right,bind₁_X_right,specialInputs,← map_pow,← map_mul,← map_mul]
    intro i
    rw [coeff_C]
    split
    · have e : a^H*b^d*((c:K)*α^j) = a^H*α^j*b^d*c := by ring
      rw [e]
      obtain ⟨w,r,i,h⟩ := m
      exact ⟨w,r,i,fun σ => (h σ).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ q (by linarith : B ≤ 2*B) d) (by positivity))⟩
    exact ⟨0,rfl,isIntegral_zero,by intro; rw [map_zero,norm_zero]; positivity⟩
  | @step P d h i ih =>
    rw [map_mul (bind₁ _),bind₁_X_right,specialInputs,pow_succ,pow_succ]
    convert houseStep ih i y (yv i) (by positivity) q using 1
    · rw [map_mul,map_mul,map_mul]; ring
    · ring

theorem columnHouse (p : 0 ≤ A) (q : 0 ≤ B)
    (x : ScalarHouse L a A) (xa : ScalarHouse L (a*α) A)
    (y : ScalarHouse L b B) (v : I → K) (yv : ∀ i, ScalarHouse L (b*v i) B)
    (range : ∀ j ∈ E, 0 ≤ j ∧ j ≤ H) (s : Cells I E N d) (i : Fin N) :
    IntegralHouse L (s.image (a^H*b^d) α v (Pi.single i 1)) (A^H*(2*B)^d) := by
  have e : s.poly (Pi.single i 1) = candidateTerm (s.ν i) (s.j i) 1 := by
    rw [Cells.poly,sum_eq_single i,Pi.single_eq_same]
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne,candidateTerm]
    simp
  change IntegralHouse L (C _ * bind₁ _ (s.poly _)) _
  rw [e]
  exact clearedCell p q x xa y v yv range (smallCell _ _ _ (s.mem i) (by simp) (s.deg i))
