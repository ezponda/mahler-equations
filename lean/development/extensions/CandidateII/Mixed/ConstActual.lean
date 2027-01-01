import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.Integrality

/-!
# The actual reduced Witt tuple of the divided differences (Article II, Lemma 5.10 as printed)

`E : Fin r → ConstEq l q` is a list of constant equations (weight operators `S_1, …, S_r`,
repetitions allowed). `Ser j E i` is the divided difference `W_{[i+1]}` as a power series over
the integral base ring `II119.base l j` (the same ring as for the variable blocks), and
`wittRed w F ∈ W(E)` is the reduced Witt vector of a series `F`: the canonical lift
`II118.lift` with ghost components `F(z^{ℓ^n})`, reduced and embedded in `E`.
`constTuple w j E (m, i) = wittRed w (W_{[i+1]}(x^m))`.

`const_actual_generic`: the coordinates of all levels of these vectors, for all `m ≥ 1` with
`q ∤ m` and `ℓ ∤ m` and all positions, are algebraically independent over `Ω`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open WittVector II155

section Reduction
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L)

attribute [local instance] II118.psZero

theorem base_dvd (x : II119.base l j) : (l : II119.base l j) ∣ x - x ^ l := by
  rw [← II119.ker, map_sub, map_pow, ZMod.pow_card, sub_self]

/-- The constant Witt vector with ghost components `x`. -/
def cstLift : II119.base l j →+* WittVector l (II119.base l j) :=
  II118.lift l (RingHom.id _) (base_dvd j)

/-- The Witt vector of a series, with ghost components `F(z^{ℓ^n})`. -/
def serLift : PowerSeries (II119.base l j) →+* WittVector l (PowerSeries (II119.base l j)) :=
  II118.lift l (II118.expandRing _ l hp.out.ne_zero)
    (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp) ZMod.pow_card)

theorem serLift_ghost (F : PowerSeries (II119.base l j)) (n : ℕ) :
    ghostComponent n (serLift j F) =
      PowerSeries.expand (l ^ n) (pow_ne_zero _ hp.out.ne_zero) F :=
  II118.seriesGhost l (II119.residue l j) (fun u => (II119.ker l j u).mp) ZMod.pow_card F n

theorem cstLift_ghost (x : II119.base l j) (n : ℕ) : ghostComponent n (cstLift j x) = x := by
  refine (II118.ghost l _ (base_dvd j) x n).trans ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem serLift_C (x : II119.base l j) :
    serLift j (PowerSeries.C x) = WittVector.map PowerSeries.C (cstLift j x) := by
  apply II118.injective
  intro n
  rw [serLift_ghost, II118.mapGhost, cstLift_ghost, PowerSeries.expand_C]

theorem serLift_X : serLift j PowerSeries.X = teichmuller l PowerSeries.X := by
  apply II118.injective
  intro n
  rw [serLift_ghost, ghostComponent_teichmuller, PowerSeries.expand_X]

theorem serLift_expand_l (F : PowerSeries (II119.base l j)) :
    serLift j (PowerSeries.expand l hp.out.ne_zero F) = frobenius (serLift j F) := by
  apply II118.injective
  intro n
  rw [serLift_ghost, ghostComponent_frobenius, serLift_ghost]
  simp only [pow_succ]
  exact (PowerSeries.expand_mul (l ^ n) (pow_ne_zero _ hp.out.ne_zero) l hp.out.ne_zero F).symm

theorem serLift_zero (F : PowerSeries (II119.base l j)) : (serLift j F).coeff 0 = F := by
  have h := serLift_ghost j F 0
  rw [II118.formula] at h
  simpa [II118.lowerSum] using h

variable {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]

/-- The residue map of the base ring, with values in `C`. -/
def resC (𝕜 : Type) [Field 𝕜] [Algebra (ZMod l) 𝕜] : II119.base l j →+* 𝕜 :=
  (algebraMap (ZMod l) 𝕜).comp (II119.residue l j)

variable {q : ℕ} (w : Setup 𝕜 q)

/-- The reduced Witt vector of a series, in `W(E)`. -/
def wittRed (_ : Setup 𝕜 q) : PowerSeries (II119.base l j) →+* WittVector l (E 𝕜) :=
  (WittVector.map ((ps 𝕜).comp (PowerSeries.map (resC j 𝕜)))).comp (serLift j)

theorem wittRed_coeff (F : PowerSeries (II119.base l j)) (n : ℕ) :
    (wittRed j w F).coeff n = ps 𝕜 (PowerSeries.map (resC j 𝕜) ((serLift j F).coeff n)) := by
  change (WittVector.map _ (serLift j F)).coeff n = _
  rw [map_coeff]
  rfl

theorem wittRed_zero (F : PowerSeries (II119.base l j)) :
    (wittRed j w F).coeff 0 = ps 𝕜 (PowerSeries.map (resC j 𝕜) F) := by
  rw [wittRed_coeff, serLift_zero]

theorem wittRed_expand_l (F : PowerSeries (II119.base l j)) :
    wittRed j w (PowerSeries.expand l hp.out.ne_zero F) = frobenius (wittRed j w F) := by
  have h := serLift_expand_l j F
  change WittVector.map _ (serLift j _) = frobenius (WittVector.map _ (serLift j F))
  rw [h, map_frob]

theorem wittRed_expand_q (hq : q ≠ 0) (F : PowerSeries (II119.base l j)) :
    wittRed j w (PowerSeries.expand q hq F) =
      WittVector.map w.a.τ.toRingHom (wittRed j w F) := by
  have h : serLift j (PowerSeries.expand q hq F) =
      WittVector.map (II118.expandRing _ q hq) (serLift j F) :=
    II118.commutes l (II119.residue l j) (fun u => (II119.ker l j u).mp) ZMod.pow_card F q hq
  ext n
  rw [wittRed_coeff, h, map_coeff, map_coeff, wittRed_coeff]
  change _ = w.a.τ (ps 𝕜 _)
  rw [w.a.series]
  congr 1
  exact PowerSeries.map_expand q hq (resC j 𝕜) _

theorem wittRed_C (x : II119.base l j) :
    wittRed j w (PowerSeries.C x) =
      WittVector.map ((inc 𝕜).comp w.world.c) (WittVector.map (resC j 𝕜) (cstLift j x)) := by
  ext n
  rw [wittRed_coeff, serLift_C, map_coeff, map_coeff, map_coeff, PowerSeries.map_C]
  exact w.world.atC _

theorem wittRed_X : wittRed j w PowerSeries.X = WittVector.map (inc 𝕜) (teichmuller l w.world.x) := by
  change WittVector.map _ (serLift j _) = _
  rw [serLift_X, map_teichmuller, map_teichmuller]
  congr 1
  change ps 𝕜 (PowerSeries.map _ PowerSeries.X) = _
  rw [PowerSeries.map_X]
  exact w.world.atX

end Reduction

section Series
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L)

omit [CharZero K] in
theorem rat_mem_base {x : ℚ} (hx : RatLInt l x) : (x : K) ∈ II119.base l j := by
  have hn : ‖(x : ℚ_[l])‖ ≤ 1 := Padic.norm_rat_le_one fun h =>
    hp.out.one_lt.ne' (Nat.dvd_one.mp ((show Nat.Coprime x.den l from hx) ▸ Nat.dvd_gcd h dvd_rfl))
  refine ⟨(⟨(x : ℚ_[l]), hn⟩ : ℤ_[l]), ?_⟩
  change algebraMap ℚ_[l] L (x : ℚ_[l]) = j (x : K)
  rw [map_ratCast, map_ratCast]

omit [CharZero K] in
theorem lInt_mem_base {x : K} (hx : LInt l x) : x ∈ II119.base l j := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact rat_mem_base j hr

/-- An integral series over the base ring. -/
def intSer (f : ArithmeticFunction K) (hf : Integral l f) : PowerSeries (II119.base l j) :=
  PowerSeries.mk fun n => ⟨f n, lInt_mem_base j (hf n)⟩

omit [CharZero K] in
theorem intSer_map (f : ArithmeticFunction K) (hf : Integral l f) :
    PowerSeries.map (II119.base l j).subtype (intSer j f hf) = toSeries f := by
  ext n
  rw [PowerSeries.coeff_map, intSer, PowerSeries.coeff_mk, toSeries, PowerSeries.coeff_mk]
  rfl

omit [CharZero K] in
theorem subtype_inj : Function.Injective (PowerSeries.map (II119.base l j).subtype) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

/-- A rational number of `ℤ_(ℓ)` in the base ring. -/
def ratB (x : ℚ) (hx : RatLInt l x) : II119.base l j := ⟨(x : K), rat_mem_base j hx⟩

omit [CharZero K] in
theorem op_mul_eq (S : Finset ℕ) (P : ℕ →₀ ℚ) (hS : P.support ⊆ S) (h0 : ∀ d ∈ S, d ≠ 0)
    (f : ArithmeticFunction K) :
    toSeries (op P * f) = ∑ d ∈ S, PowerSeries.C (P d : K) * dilate d (toSeries f) := by
  have hs : SuppIn S (op P : ArithmeticFunction K) := fun n hn =>
    suppIn_op P n fun h => hn (hS h)
  ext n
  rw [toSeries, PowerSeries.coeff_mk, mul_apply_of_suppIn hs, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [PowerSeries.coeff_C_mul, coeff_dilate (h0 d hd), op_apply, ite_eq_right (h0 d hd)]
  split_ifs <;> simp [toSeries]

omit [CharZero K] in
theorem op_add [CharZero K] (P Q : ℕ →₀ ℚ) :
    (op (P + Q) : ArithmeticFunction K) = op P + op Q := by
  ext n
  rw [ArithmeticFunction.add_apply, op_apply, op_apply, op_apply, Finsupp.add_apply]
  by_cases h : n = 0
  · simp [h]
  · simp only [h, ite_false, Rat.cast_add]

omit [CharZero K] in
theorem op_single_mul {d : ℕ} (hd : d ≠ 0) (c : ℚ) (f : ArithmeticFunction K) :
    toSeries (op (Finsupp.single d c) * f) = PowerSeries.C (c : K) * dilate d (toSeries f) := by
  rw [op_mul_eq {d} _ Finsupp.support_single_subset (fun e he => Finset.mem_singleton.mp he ▸ hd),
    Finset.sum_singleton, Finsupp.single_eq_same]

omit [CharZero K] in
theorem op_sum_mul [CharZero K] (I : Finset ℕ) (P : ℕ → ℕ →₀ ℚ) (f : ArithmeticFunction K) :
    toSeries (op (∑ d ∈ I, P d) * f) = ∑ d ∈ I, toSeries (op (P d) * f) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h0 : (op (0 : ℕ →₀ ℚ) : ArithmeticFunction K) = 0 := by
      ext n
      rw [op_apply]
      simp
    rw [Finset.sum_empty, Finset.sum_empty, h0, zero_mul]
    ext n
    simp [toSeries]
  | insert d I hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd, op_add, add_mul, toSeries_add, ih]

omit [CharZero K] in
/-- The operator `T = a + b V_ℓ + ℓ Σ_d c_d V_d` on power series. -/
theorem symbol_mul [CharZero K] (E : ConstEq l q) (f : ArithmeticFunction K) :
    toSeries (op E.symbol * f) = PowerSeries.C (E.a : K) * toSeries f +
      PowerSeries.C (E.b : K) * PowerSeries.expand l hp.out.ne_zero (toSeries f) +
      (∑ d ∈ E.I, PowerSeries.C (E.c d : K) * dilate d (toSeries f)) * (l : PowerSeries K) := by
  have d1 : ∀ F : PowerSeries K, dilate 1 F = F := fun F => by
    rw [dilate, dite_eq_right one_ne_zero, PowerSeries.expand_one_apply]
  have dl : ∀ F : PowerSeries K, dilate l F = PowerSeries.expand l hp.out.ne_zero F := fun F => by
    rw [dilate, dite_eq_right hp.out.ne_zero]
  rw [ConstEq.symbol, op_add, op_add, add_mul, add_mul, toSeries_add, toSeries_add, op_sum_mul,
    op_single_mul one_ne_zero, op_single_mul hp.out.ne_zero, d1, dl, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [op_single_mul (by have := (E.letters d hd).1; omega), Rat.cast_mul, Rat.cast_natCast, map_mul,
    map_natCast]
  ring

end Series

section Tuple
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L) (hq : 2 ≤ q) {r : ℕ} (E : Fin r → ConstEq l q)

/-- The divided difference `W_{[i+1]}` over the integral base ring. -/
def Ser (i : ℕ) : PowerSeries (II119.base l j) :=
  intSer j (U q (chainSymbols E) i) (integral_divided_differences hq E i)

/-- `Θ_{0,1}` over the integral base ring. -/
def thB : PowerSeries (II119.base l j) := intSer j theta (integral_theta l)

/-- `V_d` over any ring, zero for `d = 0`. -/
def dilR {R : Type} [CommRing R] (d : ℕ) (F : PowerSeries R) : PowerSeries R :=
  if h : d = 0 then 0 else PowerSeries.expand d h F

/-- The extra letters of all equations of the list. -/
def allLetters : Finset ℕ := Finset.univ.biUnion fun i => (E i).I

/-- The coefficient `c_{i,d}`, zero outside the letters of the equation. -/
def cc (i : Fin r) (d : ℕ) : ℚ := if d ∈ (E i).I then (E i).c d else 0

omit hp in
theorem cc_int (i : Fin r) (d : ℕ) : RatLInt l (cc E i d) := by
  unfold cc
  split
  · exact (E i).integral d ‹_›
  · exact ratLInt_zero l

omit [CharZero K] in
theorem thB_eq : (1 - PowerSeries.X) * thB j = (PowerSeries.X : PowerSeries (II119.base l j)) := by
  apply subtype_inj j
  rw [map_mul, map_sub, map_one, PowerSeries.map_X, thB, intSer_map, toSeries_theta]

omit hp in
theorem aInt (i : Fin r) : RatLInt l (E i).a := (E i).unit_a.2

omit hp in
theorem bInt (i : Fin r) : RatLInt l (E i).b := (E i).unit_b.2

/-- (mixed:chain) over the integral base ring. -/
theorem Ser_chain (i : Fin r) : Ser j hq E i = (if i.val = 0 then thB j else 0) +
    PowerSeries.expand q (by omega) (PowerSeries.C (ratB j (E i).a (aInt E i)) * Ser j hq E i +
      PowerSeries.C (ratB j (E i).b (bInt E i)) *
        PowerSeries.expand l hp.out.ne_zero (Ser j hq E i) +
      (∑ d ∈ allLetters E, PowerSeries.C (ratB j (cc E i d) (cc_int E i d)) *
        dilR d (Ser j hq E i)) * (l : PowerSeries (II119.base l j)) +
      (if 0 < i.val then Ser j hq E (i.val - 1) else 0)) := by
  classical
  apply subtype_inj j
  have sC : ∀ x : ℚ, ∀ hx, PowerSeries.map (II119.base l j).subtype (PowerSeries.C (ratB j x hx)) =
      PowerSeries.C (x : K) := fun x hx => PowerSeries.map_C _ _
  have sS : ∀ i, PowerSeries.map (II119.base l j).subtype (Ser j hq E i) =
      toSeries (U q (chainSymbols E) i) := fun i => intSer_map j _ _
  have sD : ∀ d F, PowerSeries.map (II119.base l j).subtype (dilR d F) =
      dilate d (PowerSeries.map (II119.base l j).subtype F) := by
    intro d F
    unfold dilR dilate
    split
    · exact map_zero _
    · exact PowerSeries.map_expand _ _ _ _
  have hq0 : q ≠ 0 := by omega
  have sumE : ∑ d ∈ (E i).I, PowerSeries.C (((E i).c d : ℚ) : K) *
        dilate d (toSeries (U q (chainSymbols E) i)) =
      ∑ d ∈ allLetters E, PowerSeries.C ((cc E i d : ℚ) : K) *
        dilate d (toSeries (U q (chainSymbols E) i)) := by
    rw [← Finset.sum_subset (s₁ := (E i).I) (s₂ := allLetters E)
      (fun d hd => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [cc, ite_eq_left hd]
    · intro d _ hd
      rw [cc, ite_eq_right hd, Rat.cast_zero, map_zero, zero_mul]
  have inner : PowerSeries.map (II119.base l j).subtype
      (PowerSeries.C (ratB j (E i).a (aInt E i)) * Ser j hq E i +
        PowerSeries.C (ratB j (E i).b (bInt E i)) *
          PowerSeries.expand l hp.out.ne_zero (Ser j hq E i) +
        (∑ d ∈ allLetters E, PowerSeries.C (ratB j (cc E i d) (cc_int E i d)) *
          dilR d (Ser j hq E i)) * (l : PowerSeries (II119.base l j))) =
      toSeries (op (E i).symbol * U q (chainSymbols E) i) := by
    rw [symbol_mul, sumE]
    simp only [map_add, map_mul, map_sum, map_natCast, PowerSeries.map_expand, sC, sS, sD]
  have ch := U_chain (K := K) (by omega : q ≠ 1) (chainSymbols E) i.val
  rw [chainSymbols_of_lt, sub_mul, one_mul, sub_eq_iff_eq_add, mul_assoc] at ch
  have h2 := congrArg toSeries ch
  rw [toSeries_add, toSeries_dil_mul hq0] at h2
  rw [sS, map_add, PowerSeries.map_expand, map_add, inner, map_add]
  refine h2.trans ?_
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ 0 < i.val), map_zero, map_zero, add_zero, thB,
      intSer_map, h0]
    rfl
  · rw [ite_eq_right h0.ne', ite_eq_left h0, map_zero, zero_add, sS, add_comm]
    congr 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hk]
    change toSeries (dil q * U q (chainSymbols E) k) = _
    exact toSeries_dil_mul hq0 _

omit hp in
theorem dvd_letter (i : Fin r) {d : ℕ} (hd : d ∈ (E i).I) : d ≠ 0 ∧ Nat.Coprime d q ∧
    Nat.Coprime d l := by
  obtain ⟨h1, h2⟩ := (E i).letters d hd
  exact ⟨by omega, Nat.Coprime.coprime_mul_right_right h2, Nat.Coprime.coprime_mul_left_right h2⟩

/-- The constant sites: `m ≥ 1`, `q ∤ m`, `ℓ ∤ m`. -/
abbrev CSite (l q : ℕ) := {m : ℕ // m ≠ 0 ∧ ¬ q ∣ m ∧ ¬ l ∣ m}

/-- The site `d m` (`m` itself when `d` is not a letter). -/
def chSite (l q d : ℕ) (m : CSite l q) : CSite l q :=
  if h : d ≠ 0 ∧ Nat.Coprime d q ∧ Nat.Coprime d l then
    ⟨d * m.val, mul_ne_zero h.1 m.2.1, fun H => m.2.2.1 (h.2.1.symm.dvd_of_dvd_mul_left H),
      fun H => m.2.2.2 (h.2.2.symm.dvd_of_dvd_mul_left H)⟩
  else m

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] [Algebra (ZMod l) 𝕜]
  (w : Setup 𝕜 q)

theorem ratB_unit {x : ℚ} (h : x.num.natAbs.Coprime l ∧ x.den.Coprime l) :
    IsUnit (ratB j x h.2) := by
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hp.out.one_lt.ne' ((Nat.coprime_zero_left l).mp h.1)
  have hi : RatLInt l x⁻¹ := by
    unfold RatLInt
    rw [Rat.den_inv_of_ne_zero x0]
    exact h.1
  refine IsUnit.of_mul_eq_one (ratB j x⁻¹ hi) (Subtype.ext ?_)
  change (x : K) * ((x⁻¹ : ℚ) : K) = 1
  rw [← Rat.cast_mul, mul_inv_cancel₀ x0, Rat.cast_one]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem res_unit {x : ℚ} (h : x.num.natAbs.Coprime l ∧ x.den.Coprime l) :
    (WittVector.map (resC j 𝕜) (cstLift j (ratB j x h.2))).coeff 0 ≠ 0 := by
  have hu := ((ratB_unit j h).map (cstLift j)).map (WittVector.map (resC j 𝕜))
  have := hu.map (WittVector.constantCoeff (p := l) (R := 𝕜))
  exact this.ne_zero

/-- The reduced weights of the list. -/
def actualWeights (𝕜 : Type) [Field 𝕜] [Algebra (ZMod l) 𝕜] : ConstWeights l 𝕜 (CSite l q) r where
  a i := WittVector.map (resC j 𝕜) (cstLift j (ratB j (E i).a (aInt E i)))
  b i := WittVector.map (resC j 𝕜) (cstLift j (ratB j (E i).b (bInt E i)))
  D := allLetters E
  c i d := WittVector.map (resC j 𝕜) (cstLift j (ratB j (cc E i d) (cc_int E i d)))
  child := chSite l q
  a0 i := res_unit j (E i).unit_a
  b0 i := res_unit j (E i).unit_b

/-- The reduced Witt vectors of the series `W_{[i+1]}(x^m)`. -/
def constTuple (k : CSite l q × Fin r) : WittVector l (II155.E 𝕜) :=
  wittRed j w (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq E k.2))

/-- The reduced Witt vector of `Θ_{0,1}(x^m) = x^m/(1-x^m)`. -/
def thetaW (m : CSite l q) : WittVector l (O 𝕜) :=
  Ring.inverse (1 - teichmuller l w.world.x ^ m.val) * teichmuller l w.world.x ^ m.val

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] [Algebra (ZMod l) 𝕜] hp in
theorem one_sub_ne (m : CSite l q) : (1 : O 𝕜) - w.world.x ^ m.val ≠ 0 := by
  intro h
  have h1 := w.world.transcendental (1 - Polynomial.X ^ m.val) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, h])
  have h2 := congrArg (Polynomial.coeff · 0) h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, Ne.symm m.2.1, ite_false, sub_zero] at h2
  exact one_ne_zero h2

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [Algebra (ZMod l) 𝕜] in
theorem unit_one_sub (m : CSite l q) :
    IsUnit (1 - teichmuller l w.world.x ^ m.val : WittVector l (O 𝕜)) := by
  apply isUnit_of_coeff_zero_ne_zero
  have e : (1 - teichmuller l w.world.x ^ m.val : WittVector l (O 𝕜)).coeff 0 =
      1 - w.world.x ^ m.val := by
    change WittVector.constantCoeff (1 - teichmuller l w.world.x ^ m.val) = _
    have ht : WittVector.constantCoeff (teichmuller l w.world.x) = w.world.x :=
      teichmuller_coeff_zero l _
    rw [map_sub, map_one, map_pow, ht]
  rw [e]
  exact one_sub_ne w m

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [Algebra (ZMod l) 𝕜] in
theorem thetaW_mul (m : CSite l q) :
    (1 - teichmuller l w.world.x ^ m.val) * thetaW w m = teichmuller l w.world.x ^ m.val := by
  rw [thetaW, ← mul_assoc, Ring.mul_inverse_cancel _ (unit_one_sub w m), one_mul]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [Algebra (ZMod l) 𝕜] in
theorem thetaW_zero (m : CSite l q) : (thetaW w m).coeff 0 = thetaO w m.val := by
  have h := congrArg (WittVector.constantCoeff (p := l) (R := O 𝕜)) (thetaW_mul w m)
  have ht : WittVector.constantCoeff (teichmuller l w.world.x) = w.world.x :=
    teichmuller_coeff_zero l _
  rw [map_mul, map_sub, map_one, map_pow, ht] at h
  have h2 : thetaO w m.val = w.world.x ^ m.val / (1 - w.world.x ^ m.val) := by
    rw [thetaO, thetaRat, map_div₀, II174.rho_rf, II174.rho_rf]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      pow_one]
  rw [h2, eq_div_iff (one_sub_ne w m), mul_comm]
  exact h

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem wittRed_theta (m : CSite l q) :
    wittRed j w (PowerSeries.expand m.val m.2.1 (thB j)) =
      WittVector.map (inc 𝕜) (thetaW w m) := by
  have h := congrArg (fun F => wittRed j w (PowerSeries.expand m.val m.2.1 F)) (thB_eq (l := l) j)
  simp only [map_mul, map_sub, map_one, PowerSeries.expand_X, map_pow, wittRed_X] at h
  have h2 := congrArg (WittVector.map (inc 𝕜)) (thetaW_mul w m)
  rw [map_mul, map_sub, map_one, map_pow] at h2
  have hu := (unit_one_sub w m).map (WittVector.map (inc 𝕜))
  rw [map_sub, map_one, map_pow] at hu
  exact hu.mul_left_cancel (h.trans h2.symm)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The reduced tuple solves `X = Φ_c(σ X)`. -/
theorem constTuple_eq (k : CSite l q × Fin r) :
    constTuple j hq E w k = WittVector.map (inc 𝕜) (cvec (thetaW w) k) +
      WittVector.map w.a.τ.toRingHom
        (Lop (actualWeights j E 𝕜) ((inc 𝕜).comp w.world.c) (constTuple j hq E w) k) := by
  obtain ⟨m, i⟩ := k
  have hq0 : q ≠ 0 := by omega
  have comm : ∀ a b (ha : a ≠ 0) (hb : b ≠ 0) (F : PowerSeries (II119.base l j)),
      PowerSeries.expand a ha (PowerSeries.expand b hb F) =
        PowerSeries.expand b hb (PowerSeries.expand a ha F) := by
    intro a b ha hb F
    rw [← PowerSeries.expand_mul, ← PowerSeries.expand_mul]
    simp only [mul_comm]
  have sC : ∀ (x : ℚ) (hx : RatLInt l x), wittRed j w (PowerSeries.expand m.val m.2.1 (PowerSeries.C (ratB j x hx))) =
      WittVector.map ((inc 𝕜).comp w.world.c)
        (WittVector.map (resC j 𝕜) (cstLift j (ratB j x hx))) := by
    intro x hx
    rw [PowerSeries.expand_C, wittRed_C]
  have sD : ∀ d ∈ allLetters E, wittRed j w (PowerSeries.expand m.val m.2.1
      (dilR d (Ser j hq E i))) = constTuple j hq E w (chSite l q d m, i) := by
    intro d hd
    obtain ⟨i', -, hd⟩ := Finset.mem_biUnion.mp hd
    have hd' := dvd_letter E i' hd
    rw [dilR, dite_eq_right hd'.1, comm, ← PowerSeries.expand_mul]
    have hc : ∃ pf, chSite l q d m = ⟨d * m.val, pf⟩ := ⟨_, dite_eq_left hd'⟩
    obtain ⟨pf, hc⟩ := hc
    rw [hc]
    rfl
  have sP : wittRed j w (PowerSeries.expand m.val m.2.1
      (if 0 < i.val then Ser j hq E (i.val - 1) else 0)) =
        (cpar (m, i)).elim 0 (constTuple j hq E w) := by
    unfold cpar
    by_cases h0 : 0 < i.val
    · simp only [h0, ite_true, dite_true, Option.elim_some, constTuple]
    · simp only [h0, ite_false, dite_false, Option.elim_none, map_zero]
  have sT : wittRed j w (PowerSeries.expand m.val m.2.1 (if i.val = 0 then thB j else 0)) =
      WittVector.map (inc 𝕜) (cvec (thetaW w) (m, i)) := by
    unfold cvec
    by_cases h0 : i.val = 0
    · simp only [h0, ite_true, wittRed_theta]
    · simp only [h0, ite_false, map_zero]
  conv_lhs => rw [constTuple, Ser_chain]
  rw [map_add, map_add, sT, comm m.val q, wittRed_expand_q]
  congr 2
  simp only [map_add, map_mul, map_sum, map_natCast]
  rw [sC, sC, sP, comm m.val l, wittRed_expand_l]
  unfold Lop
  congr 3
  exact Finset.sum_congr rfl fun d hd => by rw [sC, sD d hd]; rfl

variable [Algebra.IsAlgebraic (ZMod l) 𝕜]

/-- **Article II, Lemma 5.10 (`mixed:diffgen`).** For any list of weight operators
`S_1, …, S_r` the reduced Witt coordinates of the series `W_{[i]}(x^m)`, at all constant sites
`m` and all Witt levels, are algebraically independent over `Ω`. -/
theorem const_actual_generic (co : Nat.Coprime q l) : Function.Injective
    (MvPolynomial.eval₂Hom (inc 𝕜) (fun k : CKey (CSite l q) r =>
      (constTuple j hq E w k.1).coeff k.2)) := by
  refine const_witt_generic w (actualWeights j E 𝕜) ?_ (fun m : CSite l q => m.val)
    Subtype.val_injective (fun m => m.2.2.1) (fun m => ?_) (constTuple j hq E w) (thetaW w)
    (thetaW_zero w) (fun k => PowerSeries.map (resC j 𝕜)
      (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq E k.2))) (fun k => wittRed_zero j w _)
    (constTuple_eq j hq E w)
  · intro h
    have := (CharP.cast_eq_zero_iff 𝕜 l q).mp h
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp (co ▸ Nat.dvd_gcd this dvd_rfl))
  · exact fun h => m.2.2.2 ((CharP.cast_eq_zero_iff 𝕜 l _).mp h)

end Tuple

end CandidateII.Mixed
