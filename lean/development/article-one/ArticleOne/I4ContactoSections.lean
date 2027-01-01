import ArticleOne.I4ContactoPole
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
variable {p n d : ℕ} {S T : Series}

lemma Represents.rotate {R : RatFunc K} (h : Represents R S) (g : Rot p) :
    Represents (rot g.val R) (ArticleI.rotate g S) := by
  obtain ⟨P,Q,q,rfl,e⟩ := h
  refine ⟨shift g.val P,shift g.val Q,(map_ne_zero_iff _ (shift_inj _)).mpr q,?_,?_⟩
  · rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply_div]
  · rw [shiftSeries,shiftSeries,e]
    exact map_mul (PowerSeries.rescale (rootVal p g)) _ _

lemma toSeed {ok : ℕ → Option Label → Prop} (h : S ∈ seedSpan ok) : S ∈ seedSpace := by
  apply Submodule.span_mono _ h
  rintro _ ⟨e,he,a,_,rfl⟩
  exact ⟨e,he,a,rfl⟩

lemma highAvoid (hp : p.Prime) (hd : ¬ p^n ∣ d) (a : Option Label) (h : S ∈ seedSpace) :
    V (p^n) S ∈ avoids d a := by
  have pn := pow_ne_zero n hp.ne_zero
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨e,he,b,rfl⟩ := h
    exact Submodule.subset_span ⟨p^n*e,Nat.mul_pos (Nat.pos_of_ne_zero pn) he,b,
      Or.inl (fun eq => hd ⟨e,eq.symm⟩),Vcompose pn he.ne' _⟩
  | zero => simp [Vexpand pn]
  | add x y _ _ hx hy =>
    rw [Vexpand pn,map_add,← Vexpand,← Vexpand]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Vexpand pn,map_smul,← Vexpand]
    exact Submodule.smul_mem _ _ hx

lemma fixedAvoid (hp : p.Prime) (hd : ¬ p^n ∣ d) (a : Option Label)
    (h : S ∈ seedSpace) {g : Rot p} (prim : IsPrimitiveRoot (rootVal p g) (p^n))
    (fix : rotate g S = S) : S ∈ avoids d a := by
  have e : V (p^n) (down (p^n) S) = S := by
    apply PowerSeries.ext
    intro i
    rw [V,PowerSeries.coeff_mk,downCoeff]
    split
    next hi => rw [Nat.mul_div_cancel' hi]
    next hi =>
      have t := congrArg (PowerSeries.coeff i) fix
      change PowerSeries.coeff i (PowerSeries.rescale (rootVal p g) S) = _ at t
      rw [PowerSeries.coeff_rescale] at t
      by_contra v
      exact hi ((prim.pow_eq_one_iff_dvd i).mp (mul_right_cancel₀ (Ne.symm v)
        (t.trans (one_mul _).symm)))
  exact e ▸ highAvoid hp hd a (downPower hp h n)

lemma forbidden (a : Option Label) (hd : 0 < d) {c : K} (hc : c ≠ 0)
    (rest : S - c • V d (basisSeed a) ∈ avoids d a) (clean : S ∈ avoids d a) : False := by
  have t := (avoids d a).sub_mem clean rest
  rw [sub_sub_cancel] at t
  exact primitiveSpot hd a (by simpa [smul_smul,hc] using (avoids d a).smul_mem c⁻¹ t)

lemma cleanAvoid {q : ℕ} (dv : q ∣ d) (a : Option Label)
    (h : S ∈ allowed (fun r => ¬ q ∣ r)) : S ∈ avoids d a := by
  apply Submodule.span_mono _ h
  rintro _ ⟨r,hr,b,⟨bad,_⟩,rfl⟩
  exact ⟨r,hr,b,Or.inl (fun e => bad (e.symm ▸ dv)),rfl⟩

lemma Term.reg (x : Term p) : Reg 0 x.rat := by
  apply ofDvd (RatFunc.denom_div_dvd _ _)
  rw [eval_comp,eval_pow,eval_X,zero_pow x.pos.ne']
  change ((den x.a).comp _).eval 0 ≠ 0
  simp [eval_comp,denZero]

lemma Term.zero (x : Term p) : PowerSeries.constantCoeff x.ps = 0 := by
  rw [ps,← PowerSeries.coeff_zero_eq_constantCoeff_apply,map_smul]
  change x.c • PowerSeries.coeff 0 (PowerSeries.rescale _ _) = 0
  rw [PowerSeries.coeff_rescale,V,PowerSeries.coeff_mk,ite_eq_left (dvd_zero _),
    Nat.zero_div,PowerSeries.coeff_zero_eq_constantCoeff_apply,basisZero,mul_zero,smul_zero]

lemma evalZero {F : RatFunc K} (h : Represents F S) (z : PowerSeries.constantCoeff S = 0) :
    RatFunc.eval (RingHom.id K) 0 F = 0 := by
  have t := congrArg PowerSeries.constantCoeff h.reduced
  rw [map_mul,z,mul_zero,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe,coeff_zero_eq_eval_zero] at t
  change F.num.eval 0 / F.denom.eval 0 = 0
  rw [t,zero_div]

lemma regSubZero {F U : RatFunc K} (r : Reg 0 F) (s : Reg 0 U)
    (z : RatFunc.eval (RingHom.id K) 0 F = 0)
    (v : RatFunc.eval (RingHom.id K) 0 U = 0) : RatFunc.eval (RingHom.id K) 0 (F-U) = 0 := by
  have t := RatFunc.eval_add (RingHom.id K) 0 (x := F-U) (y := U) (r.sub s) s
  rwa [sub_add_cancel,z,v,add_zero,eq_comm] at t

lemma polyAvoid (E : K[X]) (e0 : E.coeff 0 = 0) (a : Option Label)
    (e : E.coeff d = 0 ∨ a ≠ none) : (E : Series) ∈ avoids d a := by
  have t := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K)) E.as_sum_range_C_mul_X_pow
  rw [map_sum] at t
  change (E : Series) = _ at t
  rw [t]
  apply Submodule.sum_mem
  intro i _
  change ((C (E.coeff i)*X^i : K[X]) : Series) ∈ _
  by_cases z : E.coeff i = 0
  · simp [z]
  have hi : i ≠ 0 := fun u => z (u.symm ▸ e0)
  have cond : i ≠ d ∨ none ≠ a := by
    rcases e with eq|ne
    · exact Or.inl (fun u => z (u.symm ▸ eq))
    · exact Or.inr ne.symm
  have m : V i (basisSeed none) ∈ avoids d a :=
    Submodule.subset_span ⟨i,Nat.pos_of_ne_zero hi,none,cond,rfl⟩
  simpa [PowerSeries.smul_eq_C_mul,basisSeed,seedSequence,impulseSeed,Vexpand hi] using
    (avoids d a).smul_mem (E.coeff i) m
