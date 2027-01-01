import Core.Return164
namespace II166
open II106 II150
variable {C Ω E : Type} [Field C] [Field Ω] [Field E]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}

theorem kCompare (w : World C Ω E) (h : Local21 t w) (cop : Nat.Coprime q l)
    (c : I) (m : ℕ) (hm : valid l q m) (i j M : ℕ) (hj : 1 ≤ j) (u v : Ω) (hu : u ≠ 0) :
    let a := weightAt w m (t.A c)
    let δ := (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m) / a
    (q:Ω)^i * a * u = ((q:Ω)^j*a)^M * w.σ u →
    (M = 1 → ((q:Ω)^(j-1)*a)*v + (q:Ω)^(j-1)*a*
      (δ + ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω)) = (q:Ω)^j*a*w.σ v) → False := by
  intro a δ U V
  have ha : a ≠ 0 := (h.2.1 c m hm).1
  have qc : (q:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have qo : (q:Ω) ≠ 0 := by simpa using (map_ne_zero w.c).mpr qc
  let γ := (q:C)^i / ((q:C)^j)^M
  have hg : γ ≠ 0 := div_ne_zero (pow_ne_zero _ qc) (pow_ne_zero _ (pow_ne_zero _ qc))
  have eq : w.σ u/u = w.c γ * (a^1 / a^M) := by
    rw [div_eq_iff hu]
    unfold γ
    rw [map_div₀,map_pow,map_pow,map_pow,map_natCast,pow_one,div_mul_div_comm,div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ qo)) (pow_ne_zero _ ha))]
    rw [mul_pow] at U
    exact (mul_comm ..).trans U.symm
  have hm1 : M = 1 := (h.2.2.1 c m c m hm hm u hu γ hg 1 M eq).1.symm
  specialize V hm1
  let z : ZMod l := ((j-1 : ℕ) : ZMod l) * (q:ZMod l)⁻¹ * (Nat.choose q 2:ZMod l)
  have hz : (z.val : Ω) = ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω) := by
    let φ := ZMod.castHom (dvd_refl l) Ω
    rw [← map_natCast φ,ZMod.natCast_zmod_val]
    simp only [z,map_mul,map_natCast,map_inv₀]
  apply (h.2.2.2 c m hm).2.1 ⟨z.val,z.val_lt⟩
  refine ⟨v,?_⟩
  change (q:Ω) * w.σ v - v = δ + (z.val : Ω)
  rw [hz,sub_eq_iff_eq_add]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j-1) qo) ha)
  conv at V => rhs; rw [show (q:Ω)^j = (q:Ω)^(j-1) * q by rw [← pow_succ,Nat.sub_add_cancel hj]]
  rw [mul_add,add_comm]
  exact (by ring : (q:Ω)^(j-1)*a*(q*w.σ v) = (q:Ω)^(j-1)*q*a*w.σ v).trans V.symm
end II166
