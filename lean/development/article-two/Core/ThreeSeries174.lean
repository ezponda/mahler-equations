import Core.ThreeEnd174
import Core.TwoStable174
noncomputable section
namespace II174
open II106 II150 II155 PowerSeries
variable {C : Type} [Field C] {q m : ℕ} (w : Setup C q) (m : ℕ) (hm : 0 < m)
private def embed : PowerSeries C →+* E C :=
  w.world.ps.comp (PowerSeries.expand m hm.ne').toRingHom

private theorem seriesField (f : O C)
    (series : ∃ F, w.world.inc f = w.world.ps (expand m hm.ne' F)) (z : O C)
    (hz : letI := (rho w m hm).toAlgebra
          z ∈ IntermediateField.adjoin (RatFunc C) ({f} : Set (O C))) :
    ∃ A B, embed w m hm B ≠ 0 ∧ w.world.inc z = embed w m hm A / embed w m hm B := by
  let := (rho w m hm).toAlgebra
  let ψ := embed w m hm
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨F,hF⟩ := series
    rw [Set.mem_singleton_iff] at hy
    exact ⟨F,1,by simp,by rw [hy,map_one,div_one]; exact hF⟩
  | algebraMap r =>
    have eq (P : Polynomial C) : w.world.inc (rho w m hm (II106.rf P)) = ψ P.toPowerSeries :=
      (congrArg w.world.inc (rho_rf w m hm P)).trans (expandedPoly w m hm P)
    refine ⟨r.num.toPowerSeries,r.denom.toPowerSeries,?_,?_⟩
    · change ψ _ ≠ 0
      rw [← eq,II106.rf,map_ne_zero_iff _ w.world.inc.injective,
        map_ne_zero_iff _ (rho w m hm).injective,map_ne_zero_iff _ (RatFunc.algebraMap_injective C)]
      exact r.denom_ne_zero
    · change w.world.inc (rho w m hm r) = ψ _ / ψ _
      rw [← eq,← eq,← map_div₀,← map_div₀,II106.rf,II106.rf,RatFunc.num_div_denom]
  | add x y _ _ hx hy =>
    obtain ⟨A,B,hB,e⟩ := hx
    obtain ⟨D,F,hF,g⟩ := hy
    exact ⟨A*F+B*D,B*F,by rw [map_mul]; exact mul_ne_zero hB hF,by
      rw [map_add,e,g,div_add_div _ _ hB hF,map_add,map_mul,map_mul,map_mul]⟩
  | inv x _ hx =>
    obtain ⟨A,B,hB,e⟩ := hx
    by_cases h : ψ A = 0
    · exact ⟨0,1,by simp,by rw [map_inv₀,e,h]; simp⟩
    · exact ⟨B,A,h,by rw [map_inv₀,e,inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A,B,hB,e⟩ := hx
    obtain ⟨D,F,hF,g⟩ := hy
    exact ⟨A*D,B*F,by rw [map_mul]; exact mul_ne_zero hB hF,by
      rw [map_mul,e,g,div_mul_div_comm,map_mul,map_mul]⟩

private theorem rootDegree (f : O C)
    (series : ∃ F, w.world.inc f = w.world.ps (expand m hm.ne' F))
    (z : O C) (hz : letI := (rho w m hm).toAlgebra
          z ∈ IntermediateField.adjoin (RatFunc C) ({f} : Set (O C)))
    (e : ℕ) (_he : 0 < e) (pow : z^e = w.world.x^m) : e = 1 := by
  obtain ⟨A,B,hB,h⟩ := seriesField w m hm f series z hz
  have inj : Function.Injective (embed w m hm) := by
    intro x y heq
    have d := w.world.inj heq
    change expand m hm.ne' x = expand m hm.ne' y at d
    apply PowerSeries.ext
    intro n
    simpa only [coeff_expand_mul] using congrArg (coeff (m*n)) d
  have H := congrArg w.world.inc pow
  rw [map_pow,h,div_pow,map_pow,← w.world.atX,div_eq_iff (pow_ne_zero _ hB)] at H
  have eq : A^e = PowerSeries.X * B^e := by
    apply inj
    rw [map_pow,map_mul,map_pow,H]
    simp [embed,expand_X]
  have bn : B ≠ 0 := by intro hb; exact hB (by rw [hb,map_zero])
  have ht := congrArg (fun r : PowerSeries C => r.order.toNat) eq
  have hb : (B^e).order ≠ ⊤ := mt order_eq_top.mp (pow_ne_zero _ bn)
  simp only [order_mul,order_X] at ht
  rw [ENat.toNat_add (by simp) hb] at ht
  simp only [order_pow,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,ENat.toNat_one] at ht
  have hd : e ∣ 1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right e B.order.toNat)).mpr
    rw [← ht]; exact dvd_mul_right _ _
  exact Nat.eq_one_of_dvd_one hd

theorem seriesDescent (st : StableTwo w m hm) : SeriesDescent w m hm (rho w m hm) := by
  intro f h series
  obtain ⟨e,ξ,τ,he,_,hc,hx,_,⟨z,hz⟩,hmem⟩ := st f h
  have e1 := rootDegree w m hm f series _ hmem e he hx
  rw [e1,pow_one] at hx
  have agree (P : Polynomial C) :
      rho w m hm (algebraMap (Polynomial C) (RatFunc C) P) =
      τ (algebraMap (Polynomial C) (RatFunc C) P) := by
    induction P using Polynomial.induction_on' with
    | add p r p' r' => rw [map_add,map_add,map_add,p',r']
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X,map_mul,map_mul,map_pow,map_pow,hc,rho_C,rho_X,hx]
  refine ⟨z,Eq.trans ?_ hz⟩
  rw [← RatFunc.num_div_denom z,map_div₀,map_div₀,agree,agree]

end II174
