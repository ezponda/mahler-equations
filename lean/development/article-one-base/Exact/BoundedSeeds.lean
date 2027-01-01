import Exact.SeedSupport

/-! Quantitative refinement of Expansion. The mask for an induced
character uses dilations at most the radical of the modulus. -/
noncomputable section
namespace ArticleI
open PowerSeries DirichletCharacter

def seedBound (n : ℕ) := seedSpan fun d _ => d ≤ n

theorem basicBound (a : Option Label) : seed (seedSequence a) ∈ seedBound 1 :=
  Submodule.subset_span ⟨1,Nat.one_pos,a,le_rfl,(Vone _).symm⟩

theorem boundRaise {f : Series} {n m : ℕ} (le : n ≤ m) (t : f ∈ seedBound n) :
    f ∈ seedBound m := by
  apply Submodule.span_mono _ t
  rintro _ ⟨d,h,a,e,rfl⟩
  exact ⟨d,h,a,e.trans le,rfl⟩

theorem boundDilate {d m : ℕ} (hd : 0 < d) {f : Series} (hf : f ∈ seedBound m) :
    V d f ∈ seedBound (d*m) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨e,he,a,le,rfl⟩ := h
    exact Submodule.subset_span ⟨d*e,Nat.mul_pos hd he,a,Nat.mul_le_mul_left d le,
      Vcompose hd.ne' he.ne' _⟩
  | zero => simp [Vexpand hd.ne']
  | add x y _ _ hx hy =>
    rw [Vexpand hd.ne',map_add,← Vexpand,← Vexpand]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Vexpand hd.ne',map_smul,← Vexpand]
    exact Submodule.smul_mem _ a hx

theorem maskBound (a : Option Label) {s : Finset ℕ} (hs : PrimeSet s) :
    masked (seedSequence a) s ∈ seedBound (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : masked (seedSequence a) ∅ = seed (seedSequence a) := by
      ext n
      simp [masked,seed]
    rw [e]
    simp only [Finset.prod_empty];exact basicBound a
  | @insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have ht : PrimeSet s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [maskStep _ ht hp h]
    rw [Finset.prod_insert h]
    exact Submodule.sub_mem _ (boundRaise (Nat.le_mul_of_pos_left _ hp.pos) (ih ht))
      (Submodule.smul_mem _ _ (boundDilate hp.pos (ih ht)))

variable {M : ℕ} [NeZero M]

theorem weightedBound (χ : DirichletCharacter K M) (k : ℕ) : weighted χ k ∈ seedBound M := by
  let a : Label := ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,k⟩
  suffices weighted χ k = masked (seedSequence (some a)) M.primeFactors by
    rw [this]
    exact boundRaise (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) (Nat.prod_primeFactors_dvd M)) <| maskBound _ (fun _ h => (Nat.mem_primeFactors.mp h).1)
  apply PowerSeries.ext
  intro n
  by_cases hz : n = 0
  · simp [weighted,masked,hz]
  by_cases h : n.Coprime M
  · have u (p) (hp : p ∈ M.primeFactors) : ¬p ∣ n := fun hn =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,(Nat.mem_primeFactors.mp hp).1,hn,
        (Nat.mem_primeFactors.mp hp).2.1⟩) h
    have e := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    simp only [Int.cast_natCast] at e
    rw [weighted,masked,coeff_mk,coeff_mk,if_neg hz,if_pos ⟨hz,u⟩]
    simp [seedSequence,labelValue,a,e]
  · obtain ⟨p,hp,hn,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hn' : ¬ (∀ q ∈ M.primeFactors, ¬q ∣ n) :=
      fun f => f p (Nat.mem_primeFactors.mpr ⟨hp,hm,NeZero.ne _⟩) hn
    have e := (χ.apply_eq_zero_iff n).mpr (mt Nat.isCoprime_iff_coprime.mp h)
    simp only [Int.cast_natCast] at e
    rw [weighted,masked,coeff_mk,coeff_mk,if_neg hz,if_neg (fun x => hn' x.2),e,mul_zero]

theorem unitBound {a : ℕ} (ha : a.Coprime M) (k : ℕ) :
    progression M a k ∈ seedBound M := by
  classical
  let : NeZero (Monoid.exponent (ZMod M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let := enoughK (Monoid.exponent (ZMod M)ˣ)
  have ht : (M.totient : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  let u := (a : ZMod M)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr ha
  suffices progression M a k = (M.totient:K)⁻¹ •
      ∑ χ : DirichletCharacter K M, χ u⁻¹ • weighted χ k by
    rw [this]
    exact (seedBound M).smul_mem _ (Submodule.sum_mem _ (fun χ _ =>
      (seedBound M).smul_mem _ (weightedBound χ k)))
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0
  · simp [progression,weighted,h]
  have e := sum_char_inv_mul_char_eq K hu (n : ZMod M)
  simp only [progression,coeff_mk,map_smul,map_sum,smul_eq_mul,weighted,h,if_false,
    ne_eq,not_false_eq_true,true_and]
  simp_rw [← mul_assoc, mul_right_comm _ ((n:K)^k),← Finset.sum_mul,e]
  unfold u
  simp only [ZMod.natCast_eq_natCast_iff]
  split <;> simp [ht]

theorem progressionBound (a k : ℕ) : progression M a k ∈ seedBound M := by
  let d := a.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have dm : d * (M / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have da : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have nz : NeZero (M/d) := ⟨fun h => NeZero.ne M (by rw [← dm,h,mul_zero])⟩
  suffices progression M a k = (d:K)^k • V d (progression (M/d) (a/d) k) by
    rw [this]
    apply (seedBound M).smul_mem
    exact boundRaise dm.le (boundDilate hd (unitBound (Nat.coprime_div_gcd_div_gcd hd) k))
  apply PowerSeries.ext
  intro n
  by_cases hn : d ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have e : a ≡ d*m [MOD M] ↔ a/d ≡ m [MOD M/d] := by
      simpa only [da,dm] using (Nat.ModEq.mul_left_cancel_iff' (a:=a/d) (b:=m) (m:=M/d) hd.ne')
    rw [progression,map_smul,V,coeff_mk,coeff_mk,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hd,progression,coeff_mk]
    simp [hd.ne',e,mul_pow,mul_ite]
  · have h : ¬ a ≡ n [MOD M] := fun g =>
      hn ((g.dvd_iff (Nat.gcd_dvd_right a M)).mp (Nat.gcd_dvd_left a M))
    simp [progression,V,h,hn]
end ArticleI
