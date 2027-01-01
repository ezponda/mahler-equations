import Core.TwoAffine174

namespace II174
open II106 II150 II155
variable {C : Type} [Field C] [IsAlgClosed C] {q m l : ℕ} [hp : Fact l.Prime]
    [CharP C l] {w : Setup C q} {I : Type} {G : I → Type} {t : Data l q I G}

omit hp [CharP C l] in
theorem difference {hm : 0 < m} (stable : StableTwo w m hm) (a : RatFunc C) (x : O C)
    (h : w.σ x - x = rho w m hm a) : ∃ r : RatFunc C, rho w m hm r = x := by
  obtain ⟨r,hr⟩ := affine stable 1 a one_ne_zero x
    (by rw [map_one,one_mul,add_comm];exact sub_eq_iff_eq_add.mp h)
  have he : w.σ (x - rho w m hm r) = x - rho w m hm r := by
    rw [map_sub,rho_sig,hr,one_mul,map_add,sub_eq_iff_eq_add.mp h]
    abel
  obtain ⟨c,hc⟩ := w.fixed 1 (by decide) _ (by rw [pow_one];exact he)
  exact ⟨RatFunc.C c + r,by rw [map_add,rho_C]; exact (sub_eq_iff_eq_add.mp hc).symm⟩

omit hp [CharP C l] [IsAlgClosed C] in
theorem rho_weight (w : Setup C q) (m : ℕ) (hm : 0 < m) (P : Polynomial ℚ) :
    rho w m hm (II106.rf (red C P)) = weightAt w.world m P := rho_rf _ _ _ _

theorem k2 (t : Data l q I G) (w : Setup C q) (cop : Nat.Coprime q l)
    (tests : II106.tests C t) (i : I) (m : ℕ) (hm : valid l q m)
    (stable : StableTwo w m hm.1) :
    let a := weightAt w.world m (t.A i)
    let b := weightAt w.world m (t.B i)
    let d := weightAt w.world m (t.D i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.world.c (w.world.x^m) / a
    (¬ ∃ u v : O C, w.world.σ u-u = d/a ∧ w.world.σ v-a^(l-1)*v = b/a*(u-(w.world.σ u)^l)) ∧
    (∀ n : Fin l, ¬ ∃ f : O C, (q : O C)*w.world.σ f-f = δ + n.val) := by
  let A := II106.rf (red C (t.A i))
  let B := II106.rf (red C (t.B i))
  let D := II106.rf (red C (t.D i))
  let ρ := rho w m hm.1
  have ha : A ≠ 0 := (map_ne_zero_iff (algebraMap (Polynomial C) (RatFunc C))
    (IsFractionRing.injective _ _)).mpr (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (tests.1 i)).1).1
  have T := tests.2.2.2 i
  constructor
  · rintro ⟨u,v,hu,hv⟩
    obtain ⟨r,rfl⟩ := difference stable (D/A) u
      (by simp only [map_div₀,D,A,rho_weight];exact hu)
    apply T.1
    let V := B/A*(r-(II106.sig q r)^l)
    have H : w.σ v = ρ (A^(l-1))*v + ρ V := by
      rw [add_comm]
      apply sub_eq_iff_eq_add.mp
      simp only [V,A,B,rho_weight,ρ,map_div₀,map_mul,map_sub,map_pow,← rho_sig]
      exact hv
    obtain ⟨s,hs⟩ := affine stable _ _ (pow_ne_zero _ ha) v H
    refine ⟨r,s,ρ.injective ?_,?_⟩
    · rw [map_sub,map_div₀]
      simp only [ρ,← rho_sig,rho_weight]
      exact hu
    · rw [hs,add_sub_cancel_left]
  · rintro n ⟨f,hf⟩
    have q0 : (q : C) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff C l]
      exact fun h => hp.out.ne_one (Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_refl l) : l ∣ 1))
    have nq : (q : RatFunc C) ≠ 0 := by
      rw [← map_natCast (RatFunc.C : C →+* RatFunc C)]
      exact (map_ne_zero _).mpr q0
    have nz : (q : O C) ≠ 0 := by rw [← map_natCast ρ];exact (map_ne_zero _).mpr nq
    let V := II106.rf (Polynomial.X * (red C (t.A i)).derivative) / A + (n.val : RatFunc C)
    have E : (q : O C) * w.σ f - f = ρ V := by
      unfold V A ρ
      rw [map_add,map_div₀,map_natCast,rho_rf,rho_weight]
      exact hf
    have H : w.σ f = ρ ((q : RatFunc C)⁻¹)*f + ρ ((q : RatFunc C)⁻¹*V) := by
      rw [map_mul,map_inv₀,map_natCast,← mul_add,add_comm,
        ← sub_eq_iff_eq_add.mp E,inv_mul_cancel_left₀ nz]
    obtain ⟨s,hs⟩ := affine stable _ _ (inv_ne_zero nq) f H
    apply T.2.1 n
    exact ⟨s,by rw [hs,← mul_add,mul_inv_cancel_left₀ nq,add_sub_cancel_left]⟩

end II174
