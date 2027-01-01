import ArticleOne.I4ContactoPeel
open ArticleI Polynomial
namespace I4Contacto
noncomputable section

lemma Represents.reduced {F : RatFunc K} {S : Series} (h : Represents F S) :
    (F.num : Series) = (F.denom : Series)*S := by
  obtain ⟨P,Q,q,e,r⟩ := h
  have t := (RatFunc.num_mul_eq_mul_denom_iff (x := F) (p := P) q).mpr e
  have d : (Q : Series) ≠ 0 := by
    intro z
    apply q
    ext n
    simpa [coeff_coe] using congrArg (PowerSeries.coeff n) z
  apply mul_right_cancel₀ d
  rw [← coe_mul,t,coe_mul,r]
  ring

lemma Represents.seriesEq {F : RatFunc K} {S T : Series} (h : Represents F S)
    (k : Represents F T) : S = T := by
  have d : (F.denom : Series) ≠ 0 := by
    intro z
    apply RatFunc.denom_ne_zero F
    ext n
    simpa [coeff_coe] using congrArg (PowerSeries.coeff n) z
  exact mul_left_cancel₀ d (h.reduced.symm.trans k.reduced)

theorem poleCheck {F : RatFunc K} {S : Series} (rep : Represents F S)
    (zero : PowerSeries.constantCoeff S = 0) (reg : Reg 0 F) (bound : F.intDegree ≤ 0)
    (ok : ℕ → Prop) (poles : ∀ a : K, F.denom.eval a = 0 →
      ∃ M : ℕ, 0 < M ∧ a^M = 1 ∧ ∀ d, d ∣ M → ok d) : S ∈ allowed ok := by
  have n : F.num.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,← Polynomial.coeff_coe,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,rep.reduced,map_mul,zero,mul_zero]
  rw [RatFunc.intDegree] at bound
  obtain ⟨T,mem,h⟩ := decompose ok F.num F.denom reg n (by omega) poles
  rw [emb,RatFunc.num_div_denom] at h
  rwa [rep.seriesEq h]

theorem exclude {F : RatFunc K} {S : Series} (rep : Represents F S)
    (zero : PowerSeries.constantCoeff S = 0) (reg : Reg 0 F) (bound : F.intDegree ≤ 0)
    (q : ℕ) (clean : ∀ a : Kˣ, q ∣ orderOf a → Reg (a : K) F) :
    S ∈ allowed (fun d => ¬ q ∣ d) := by
  apply poleCheck rep zero reg bound
  intro a z
  have nz : a ≠ 0 := fun h => reg (h ▸ z)
  let b := Units.mk0 a nz
  have bad : ¬ Reg (b : K) F := fun h => h z
  refine ⟨orderOf b,Nat.pos_of_ne_zero (fun e => bad (clean b (by rw [e]; exact dvd_zero _))),?_,?_⟩
  · have e := congrArg Units.val (pow_orderOf_eq_one b)
    rw [Units.val_pow_eq_pow_val] at e
    exact e
  · exact fun d hd h => bad (clean b (h.trans hd))

lemma vanishingNum {F : RatFunc K} (reg : Reg 0 F)
    (z : RatFunc.eval (RingHom.id K) 0 F = 0) : F.num.eval 0 = 0 := by
  change F.num.eval 0 / F.denom.eval 0 = 0 at z
  exact (div_eq_zero_iff.mp z).resolve_right reg

theorem excludedSeries (F : RatFunc K) (reg : Reg 0 F)
    (z : RatFunc.eval (RingHom.id K) 0 F = 0) (bound : F.intDegree ≤ 0)
    (q : ℕ) (clean : ∀ a : Kˣ, q ∣ orderOf a → Reg (a : K) F) :
    ∃ S ∈ allowed (fun d => ¬ q ∣ d), Represents F S := by
  rw [RatFunc.intDegree] at bound
  rw [← RatFunc.num_div_denom F]
  apply decompose _ _ _ reg (vanishingNum reg z) (by omega)
  intro a h
  have nz : a ≠ 0 := fun e => reg (e ▸ h)
  let b := Units.mk0 a nz
  have low : ¬ q ∣ orderOf b := fun u => clean b u h
  refine ⟨orderOf b,Nat.pos_of_ne_zero (fun e => low (by rw [e]; exact dvd_zero _)),?_,
    fun d hd u => low (u.trans hd)⟩
  have e := congrArg Units.val (pow_orderOf_eq_one b)
  rw [Units.val_pow_eq_pow_val] at e
  exact e
