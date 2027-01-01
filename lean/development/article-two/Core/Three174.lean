import Core.Return169

noncomputable section
namespace II174
open II106 II150 II155 PowerSeries
variable {C : Type} [Field C] {q m l : ℕ}

/-- Consequence of 2.2 for series, with the embedding of C(X) specified. -/
def SeriesDescent (w : Setup C q) (m : ℕ) (hm : 0 < m) (κ : RatFunc C →+* O C) : Prop :=
  let _ := κ.toAlgebra
  ∀ f : O C, f ∈ IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C)) →
    (∃ F : PowerSeries C, w.world.inc f = w.world.ps (PowerSeries.expand m hm.ne' F)) →
    ∃ z : RatFunc C, κ z = f

/-- At every degree the series agrees with its projection to the m-divisible
indices. The q-expansion needs only strictly lower coefficients at a positive index. -/
theorem divisibleSupport (hm : 0 < m) (hq : 2 ≤ q) (l : ℕ)
    (F A B G : PowerSeries C)
    (h : F = expand m hm.ne' G + expand m hm.ne' A * expand q (by omega) F +
      expand m hm.ne' B * (expand q (by omega) F)^l) :
    ∃ y : PowerSeries C, F = expand m hm.ne' y := by
  let y := PowerSeries.mk fun n => coeff (m*n) F
  let R := expand m hm.ne' y
  have E (n) : coeff n F = coeff n R := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases d : m ∣ n
      · obtain ⟨k,rfl⟩ := d
        unfold R; rw [coeff_expand_mul]
        simp [y]
      have hn : 0 < n := Nat.pos_of_ne_zero (fun e => d (e.symm ▸ dvd_zero m))
      have low : (X : PowerSeries C)^n ∣ F - R := by
        apply X_pow_dvd_iff.mpr
        intro k hk
        rw [map_sub,ih k hk,sub_self]
      let T := expand q (by omega) (R:=C)
      have hd : (X : PowerSeries C)^(n+1) ∣ T F - T R := by
        rw [← map_sub]
        have e := map_dvd T low
        rw [map_pow,show T X = X^q from expand_X _ _,← pow_mul] at e
        exact (pow_dvd_pow _ (show n+1 ≤ q*n by nlinarith)).trans e
      have ex : T R = expand m hm.ne' (T y) := by
        unfold T R
        rw [← expand_mul,← expand_mul]; congr 2; exact mul_comm _ _
      let U := G + A * T y + B * (T y)^l
      have e : (X : PowerSeries C)^(n+1) ∣ F - expand m hm.ne' U := by
        conv => rhs; lhs; rw [h]
        unfold U
        rw [map_add,map_add,map_mul,map_mul,map_pow,← ex,
          add_sub_add_comm,add_sub_add_left_eq_sub,← mul_sub,← mul_sub]
        exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right
          (hd.trans (sub_dvd_pow_sub_pow _ _ l)) _)
      have H := X_pow_dvd_iff.mp e n (Nat.lt_succ_self _)
      rw [map_sub,coeff_expand_of_not_dvd _ _ _ d,sub_zero] at H
      exact H.trans (coeff_expand_of_not_dvd _ _ _ d).symm
  exact ⟨y,PowerSeries.ext E⟩

theorem expandedPoly (w : Setup C q) (m : ℕ) (hm : 0 < m) (P : Polynomial C) :
    w.world.inc (P.eval₂ w.world.c (w.world.x^m)) =
    w.world.ps (expand m hm.ne' P.toPowerSeries) := by
  induction P using Polynomial.induction_on' with
  | add p r p' r' =>
    rw [Polynomial.eval₂_add,map_add,p',r',Polynomial.coe_add,map_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.eval₂_mul,PowerSeries.expand_C,w.world.atX,w.world.atC]

theorem positiveRat (w : Setup C q) (m : ℕ) (hm : 0 < m) (κ : RatFunc C →+* O C)
    (emb : ∀ P : Polynomial C, κ (II106.rf P) = P.eval₂ w.world.c (w.world.x^m))
    (z : RatFunc C) (tiny : w.world.tiny (κ z)) :
    z.denom.eval 0 ≠ 0 ∧ z.num.eval 0 = 0 := by
  obtain ⟨Y,hY,eY⟩ := tiny
  have E : z * II106.rf z.denom = II106.rf z.num := by
    apply (eq_div_iff ?_).mp (RatFunc.num_div_denom z).symm
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr z.denom_ne_zero
  have eq := congrArg (w.world.inc.comp κ) E
  simp only [map_mul,RingHom.comp_apply,eY,emb,expandedPoly w m hm] at eq
  rw [← map_mul] at eq
  have hh := congrArg PowerSeries.constantCoeff (w.world.inj eq)
  rw [coeff_zero_eq_constantCoeff] at hY
  rw [map_mul,hY,zero_mul,constantCoeff_expand,Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero] at hh
  refine ⟨?_,hh.symm⟩
  intro hz
  obtain ⟨p,r,he⟩ := RatFunc.isCoprime_num_denom z
  have H := congrArg (Polynomial.eval (0:C)) he
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,← hh,hz,mul_zero,
    mul_zero,zero_add,Polynomial.eval_one] at H
  exact zero_ne_one H
end II174
