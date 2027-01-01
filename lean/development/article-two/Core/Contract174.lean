import Core.Curve174
import Core.TwoClose174
import Core.DeckValue174
namespace II174.Contract
open IntermediateField
variable {C Ω Γ : Type} [Field C] [Field Ω] [Algebra C Ω]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ)
    {p q : ℕ} [hp : Fact p.Prime] [CharP Ω p]

theorem near {x y a b g : Ω} (σ : Ω ≃ₐ[C] Ω) (hq : 2 ≤ q)
    (move : σ x = x^q) (ha : a ∈ C⟮x⟯) (hb : b ∈ C⟮x⟯) (hg : g ∈ C⟮x⟯)
    (va : v a ≤ 1) (vb : v b ≤ 1) (eq : y = g + a*σ y + b*(σ y)^p)
    {r : Γ} (small : r < 1) (hy : v y ≤ r)
    (scale : ∀ u ∈ C⟮x,y⟯, v (σ u) = (v u)^q) :
    Dense.Close v C⟮x⟯ r y := by
  have E (n : ℕ) : ∃ z ∈ C⟮x⟯, v (y-z) ≤ r^(n+1) := by
    induction n with
    | zero => exact ⟨0,zero_mem _,by simpa⟩
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := ih
      have sz : σ z ∈ C⟮x⟯ := Deck.maps σ (fun u hu => by
        rw [Set.mem_singleton_iff.mp hu,move];exact pow_mem (mem_adjoin_simple_self _ _) _) hz
      have yz : y-z ∈ C⟮x,y⟯ := sub_mem (mem_adjoin_pair_right _ _ _)
        ((adjoin_simple_le_iff.mpr (mem_adjoin_pair_left C x y)) hz)
      have V : v (σ (y-z)) ≤ r^(n+1+1) := by
        rw [scale _ yz]
        apply le_trans (pow_le_pow_left₀ (zero_le) h q)
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (zero_le) small.le (by nlinarith)
      refine ⟨g+a*σ z+b*(σ z)^p,add_mem (add_mem hg (mul_mem ha sz))
        (mul_mem hb (pow_mem sz _)),?_⟩
      conv_lhs => rw [eq]
      rw [add_sub_add_comm,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,← sub_pow_char,
        ← map_sub]
      apply v.map_add_le
      · rw [map_mul]
        simpa only [one_mul] using mul_le_mul va V zero_le zero_le
      · rw [map_mul,map_pow]
        apply le_trans (mul_le_mul_of_nonneg_right vb zero_le)
        rw [one_mul]
        apply le_trans (pow_le_pow_left₀ zero_le V p)
        rw [← pow_mul]
        exact pow_le_pow_of_le_one zero_le small.le (Nat.le_mul_of_pos_right _ hp.out.pos)
  intro n
  obtain ⟨z,hz,e⟩ := E n
  exact ⟨z,hz,e.trans (pow_le_pow_of_le_one zero_le small.le (by omega))⟩

variable (hC : ∀ c : C, c ≠ 0 → v (algebraMap C Ω c) = 1)
include hC in
theorem rational {x y a b g t : Ω} (σ : Ω ≃ₐ[C] Ω) (hq : 2 ≤ q)
    (move : σ x = x^q) (ha : a ∈ C⟮x⟯) (hb : b ∈ C⟮x⟯) (hg : g ∈ C⟮x⟯)
    (va : v a ≤ 1) (vb : v b ≤ 1) (eq : y = g + a*σ y + b*(σ y)^p)
    (xn : x ≠ 0) (vx : v x < 1) (vy : v y < 1)
    {e : ℕ} (ep : 0 < e) (pow : t^e = x) {ξ : C}
    (act : σ t = algebraMap C Ω ξ * t^q) (gen : C⟮x,y⟯ = C⟮t⟯) : y ∈ C⟮x⟯ := by
  have tn : t ≠ 0 := by intro h; rw [h,zero_pow ep.ne'] at pow;exact xn pow.symm
  have nz : v t ≠ 0 := (map_ne_zero v).mpr tn
  have pos := lt_of_le_of_ne zero_le nz.symm
  have small : v t < 1 := by
    by_contra! h
    exact vx.not_ge (by rw [← pow,map_pow];exact one_le_pow₀ h)
  have st : v (σ t) = v t ^ q := by
    have xi : ξ ≠ 0 := by
      intro h;rw [h,map_zero,zero_mul] at act
      exact tn (σ.injective (act.trans (map_zero σ).symm))
    rw [act,map_mul,hC _ xi,one_mul,map_pow]
  have bound (u : Ω) (hu : u ∈ C⟮x,y⟯) (un : u ≠ 0) : ∃ n : ℕ, v t ^ n ≤ v u := by
    rw [gen] at hu
    obtain ⟨k,h⟩ := Values.value v hC t tn small u hu un
    refine ⟨k.toNat,?_⟩
    rw [h,← zpow_natCast]
    exact zpow_right_anti₀ pos small.le (by omega)
  have le : v y ≤ v t := by
    by_cases h : y = 0
    · rw [h,map_zero];exact zero_le
    obtain ⟨k,hk⟩ := Values.value v hC t tn small _ (gen ▸ mem_adjoin_pair_right C x y) h
    rw [hk] at vy ⊢
    have kpos : 0 < k := (zpow_right_strictAnti₀ pos small).lt_iff_gt.mp (by simpa using vy)
    simpa using zpow_right_anti₀ pos small.le (show (1:ℤ) ≤ k by omega)
  have close := near v σ hq move ha hb hg va vb eq small le (fun u hu =>
    Values.scale v hC t small σ (by omega) st u (gen ▸ hu))
  have mt : t ∈ C⟮x,y⟯ := by rw [gen];exact mem_adjoin_simple_self _ _
  obtain ⟨z,hz,h⟩ := Dense.adjoin nz small x y bound close t mt 2
  have lt : v (t-z) < v t := h.trans_lt (by rw [sq];simpa only [mul_one] using mul_lt_mul_of_pos_left small pos)
  have ez := v.map_sub_eq_of_lt_left lt
  rw [sub_sub_cancel] at ez
  have zn : z ≠ 0 := by intro H;rw [H,map_zero] at ez;exact nz ez.symm
  obtain ⟨k,ek⟩ := Values.value v hC x xn vx z hz zn
  rw [ez,← pow,map_pow,← zpow_natCast,← zpow_mul] at ek
  have H : (1:ℤ) = e*k := (zpow_right_strictAnti₀ pos small).injective (by simpa using ek)
  have d : (e:ℤ) ∣ 1 := ⟨k,H⟩
  have ee : e = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast d)
  rw [ee,pow_one] at pow
  have m := mem_adjoin_pair_right C x y
  rwa [gen,pow] at m
end II174.Contract
