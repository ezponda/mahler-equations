import ArticleOne.I4ContactoZeroTest
open ArticleI PowerSeries Finset
namespace I4Contacto
noncomputable section
variable {p n d : ℕ} {g : Rot p}

-- Exact.Average.meanFormula, keeping the prescribed primitive root.
theorem chosenMean (prim : IsPrimitiveRoot (rootVal p g) (p^n)) (f : Series) :
    (∑ j ∈ range (p^n), rotate (g^j) f) =
      ((p^n : ℕ) : K) • V (p^n) (down (p^n) f) := by
  let d := p^n
  let w := rootVal p g
  have hw : IsPrimitiveRoot w d := prim
  apply PowerSeries.ext
  intro i
  have e (j : ℕ) : coeff i (rotate (g^j) f) = (w^i)^j * coeff i f := by
    change coeff i (rescale (rootVal p (g^j)) f) = _
    rw [coeff_rescale,map_pow,← pow_mul,mul_comm j,pow_mul]
  rw [map_sum,map_smul,V,coeff_mk,downCoeff]
  simp only [e,← sum_mul,smul_eq_mul]
  by_cases div : d ∣ i
  · have one : w^i = 1 := (hw.pow_eq_one_iff_dvd i).mpr div
    rw [ite_eq_left div,Nat.mul_div_cancel' div]
    simp [one]
  · have ne : w^i ≠ 1 := mt (hw.pow_eq_one_iff_dvd i).mp div
    rw [ite_eq_right div,geom_sum_eq ne,← pow_mul,mul_comm i,pow_mul,hw.pow_eq_one]
    simp

theorem meanAvoid (hp : p.Prime) (prim : IsPrimitiveRoot (rootVal p g) (p^n))
    (a : Option Label) (low : ¬ p^n ∣ d) (f : Series) (seed : f ∈ seedSpace)
    (diff : ∀ j : ℕ, rotate (g^j) (increment f g) ∈ avoids d a) : f ∈ avoids d a := by
  have step (i : ℕ) : rotate (g^i) f-f ∈ avoids d a := by
    induction i with
    | zero => simp [rotateOne]
    | succ i ih =>
      rw [pow_succ,rotateMul,← sub_add_sub_cancel _ (rotate (g^i) f) f,← map_sub (rotate _)]
      exact (avoids d a).add_mem (diff i) ih
  have t := (avoids d a).sum_mem (t := range (p^n)) fun j _ => step j
  rw [sum_sub_distrib,chosenMean prim,sum_const,card_range,← Nat.cast_smul_eq_nsmul K,
    ← smul_sub] at t
  have nz : ((p^n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
  have r := (avoids d a).smul_mem (((p^n : ℕ) : K)⁻¹) t
  rw [inv_smul_smul₀ nz] at r
  simpa using (avoids d a).sub_mem (highAvoid hp low a (downPower hp seed n)) r

lemma movedAvoid (q : ℕ) (cop : Nat.Coprime q p) (dv : q ∣ d)
    (a : Option Label) {F : RatFunc K} {S : Series} (rep : Represents F S)
    (zero : constantCoeff S = 0) (reg : Reg 0 F) (bound : F.intDegree ≤ 0)
    (clean : ∀ b : Kˣ, q ∣ orderOf b → Reg (b : K) F) (ξ : Rot p) :
    rotate ξ S ∈ avoids d a := by
  apply cleanAvoid dv a
  apply exclude (rep.rotate ξ) _ _ _ q
  · intro b hb
    apply regMove
    rw [← Units.val_mul]
    apply clean
    obtain ⟨i,hi⟩ := ξ.property
    have e := pow_orderOf_eq_one (ξ.val*b)
    have t := congrArg (fun y : Kˣ => y^(p^i)) e
    rw [← pow_mul,mul_pow,pow_mul ξ.val,pow_right_comm,hi,one_pow,one_mul,one_pow] at t
    exact (cop.pow_right i).dvd_of_dvd_mul_right (hb.trans (orderOf_dvd_of_pow_eq_one t))
  · change constantCoeff (rescale (rootVal p ξ) S) = 0
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff_apply,zero,mul_zero]
  · apply regMove
    rwa [mul_zero]
  · rwa [rotDeg]
