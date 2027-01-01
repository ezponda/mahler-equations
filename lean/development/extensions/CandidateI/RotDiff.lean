import CandidateI.TwoForms
import ArticleOne.I4DescensoRotationAction
import ArticleOne.I4BaseOperatorJets

/-!
# Lemma `rotdiff`(1) of Article I-R9 (rotated differences)

Article I-R9, Section `app:moved`, Lemma `rotdiff`(1): for `S = {2,3,5}`, the
series `F_a` with `F_a(0) = 0` and `(1 - V_2 - V_3 - V_5)^a F_a = z/(1-z)`, a
prime `p ∈ S` and a root of unity `η` whose order is a power of `p`, the rotated
difference `D_{a,k,η}(z) = (θ^k F_a)(ηz) - (θ^k F_a)(z)` lies in `𝓕` and
satisfies an equation whose operator is a polynomial in the two dilations `V_q`,
`V_r` with `{q, r} = S ∖ {p}`.

This file proves the statement for any alphabet of primes, any weights and any
admissible right-hand side (`rotdiff_euler`, `rotdiff_family`), by a route that
differs from the printed one: no symbols and no Fourier inversion.

* `rotated`: if `Q H = N + J` with every monomial `X^m` of `N` satisfying
  `η^{s(m)} = η` and every monomial of `J` satisfying `η^{s(m)} = 1`, then
  `N(V)(G(ηz) - G(z)) = (H(V)R)(ηz) - H(V)R` for `Q(V)G = R`. Indeed `V_d`
  commutes with `z ↦ ηz` when `η^d = η` and is fixed by it when `η^d = 1`.
* `exists_norm`: a polynomial with constant term `1` and no `X_p` divides a
  polynomial with constant term `1`, no `X_p`, and all other exponents
  divisible by `u = φ(p^e)` (iterated norms over the `u`-th roots of unity,
  as the printed `P = ∏ (1 - ω q^k X_q - ω' r^k X_r)`).
* `rotdiff_general`: for `Q = (A - cX_p)^a`, the identity
  `(A - cX_p)^a H₀^a = A^{ea} + X_p^e J₀` and the norm `AM` give
  `Q H = (AM)^{ea} + X_p^e J`; then `rotated` applies with `N = (AM)^{ea}`,
  since `ℓ^u ≡ 1 (mod p^e)` for the primes `ℓ ≠ p`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical

namespace CandidateI.RotDiff
noncomputable section

variable {S : Alphabet}

/-! ### Rotation of the argument and dilations -/

theorem rescale_V (a : K) (d : ℕ) (f : Series) :
    PowerSeries.rescale a (V d f) = V d (PowerSeries.rescale (a ^ d) f) := by
  ext n
  simp only [PowerSeries.coeff_rescale, V, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp
    · rw [Nat.mul_div_cancel_left c hd, pow_mul]
  · rw [mul_zero]

theorem rescale_smul (a c : K) (f : Series) :
    PowerSeries.rescale a (c • f) = c • PowerSeries.rescale a f := by
  ext n
  rw [PowerSeries.coeff_rescale, map_smul, map_smul, PowerSeries.coeff_rescale, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem rescale_applyOp (a : K) (P : MvPolynomial S K) (f : Series)
    (h : ∀ m ∈ P.support, a ^ index S m = a) :
    PowerSeries.rescale a (applyOp S P f) = applyOp S P (PowerSeries.rescale a f) := by
  unfold applyOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [rescale_smul, rescale_V, h m hm]

theorem rescale_applyOp_fixed (a : K) (P : MvPolynomial S K) (f : Series)
    (h : ∀ m ∈ P.support, a ^ index S m = 1) :
    PowerSeries.rescale a (applyOp S P f) = applyOp S P f := by
  unfold applyOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [rescale_smul, rescale_V, h m hm, PowerSeries.rescale_one, RingHom.id_apply]

theorem applyOp_sub (hs : PrimeSet S) (P : MvPolynomial S K) (f g : Series) :
    applyOp S P (f - g) = applyOp S P f - applyOp S P g := by
  obtain ⟨L, hL⟩ := opLinear hs P
  rw [← hL, ← hL, ← hL, map_sub]

theorem allowed_sub {f g : Series} (hf : AllowedRHS f) (hg : AllowedRHS g) :
    AllowedRHS (f - g) :=
  seedSpaceAllowed (seedSpace.sub_mem (rationalSeedSpace hf) (rationalSeedSpace hg))

/-- **The rotation step.** If `Q H = N + J`, the monomials of `N` commute with
`z ↦ ηz` and those of `J` are fixed by it, then `N(V)` takes `G(ηz) - G(z)` to
an admissible right-hand side whenever `Q(V) G` is one. -/
theorem rotated (hs : PrimeSet S) {G : Series} (hz : PowerSeries.constantCoeff G = 0)
    (Q : MvPolynomial S K) (hQ : AllowedRHS (applyOp S Q G))
    {η : K} {M : ℕ} (hM : 0 < M) (hη : η ^ M = 1)
    (H N J : MvPolynomial S K) (eq : Q * H = N + J)
    (hN : ∀ m ∈ N.support, η ^ index S m = η)
    (hJ : ∀ m ∈ J.support, η ^ index S m = 1) :
    AllowedRHS (applyOp S N (PowerSeries.rescale η G - G)) := by
  have hN' : applyOp S N G = applyOp S H (applyOp S Q G) - applyOp S J G := by
    rw [← opMul hs _ _ hz, mul_comm, eq, opAdd]
    ring1
  rw [applyOp_sub hs, ← rescale_applyOp η N G hN, hN', map_sub,
    rescale_applyOp_fixed η J G hJ]
  have e : PowerSeries.rescale η (applyOp S H (applyOp S Q G)) - applyOp S J G -
      (applyOp S H (applyOp S Q G) - applyOp S J G) =
      PowerSeries.rescale η (applyOp S H (applyOp S Q G)) - applyOp S H (applyOp S Q G) := by
    ring1
  rw [e]
  exact allowed_sub (I4Descenso.PrintedRotation.rescaleAllowed (allowedOp hs H hQ) hM hη)
    (allowedOp hs H hQ)

/-! ### Diagonal scalings and norms -/

/-- The diagonal scaling `X_s ↦ w_s X_s`. -/
def scale (w : S → K) : MvPolynomial S K →ₐ[K] MvPolynomial S K :=
  aeval fun s => C (w s) * X s

theorem scale_monomial (w : S → K) (m : S →₀ ℕ) (c : K) :
    scale w (monomial m c) = monomial m ((m.prod fun s e => w s ^ e) * c) := by
  rw [scale, aeval_monomial, monomial_eq, algebraMap_eq]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
  rw [← map_finsuppProd C, C_mul]
  ring1

theorem coeff_scale (w : S → K) (P : MvPolynomial S K) (m : S →₀ ℕ) :
    (scale w P).coeff m = (m.prod fun s e => w s ^ e) * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial m' c =>
    rw [scale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h
      rfl
    · rw [mul_zero]
  | add P Q hP hQ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hP, hQ, mul_add]

theorem scale_scale (w w' : S → K) (P : MvPolynomial S K) :
    scale w (scale w' P) = scale (w * w') P := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro s
  simp only [AlgHom.comp_apply, scale, aeval_X, map_mul, aeval_C, algebraMap_eq, Pi.mul_apply]
  ring1

theorem scale_one (P : MvPolynomial S K) : scale 1 P = P := by
  have h : scale (1 : S → K) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun s => by simp [scale]
  rw [h]
  rfl

/-- The twist `X_ℓ ↦ ω X_ℓ`. -/
def twist (ℓ : S) (ω : K) : MvPolynomial S K →ₐ[K] MvPolynomial S K :=
  scale (Function.update 1 ℓ ω)

theorem prod_update (ℓ : S) (ω : K) (m : S →₀ ℕ) :
    (m.prod fun s e => (Function.update (1 : S → K) ℓ ω s) ^ e) = ω ^ m ℓ := by
  rw [Finsupp.prod]
  by_cases h : ℓ ∈ m.support
  · rw [← Finset.mul_prod_erase _ _ h, Function.update_self, Finset.prod_eq_one, mul_one]
    intro s hs
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs), Pi.one_apply, one_pow]
  · rw [Finsupp.notMem_support_iff.mp h, pow_zero]
    apply Finset.prod_eq_one
    intro s hs
    have : s ≠ ℓ := fun e => h (e ▸ hs)
    rw [Function.update_of_ne this, Pi.one_apply, one_pow]

theorem coeff_twist (ℓ : S) (ω : K) (P : MvPolynomial S K) (m : S →₀ ℕ) :
    (twist ℓ ω P).coeff m = ω ^ m ℓ * P.coeff m := by
  rw [twist, coeff_scale, prod_update]

theorem twist_twist (ℓ : S) (ω ω' : K) (P : MvPolynomial S K) :
    twist ℓ ω (twist ℓ ω' P) = twist ℓ (ω * ω') P := by
  rw [twist, twist, twist, scale_scale]
  congr 2
  funext s
  by_cases h : s = ℓ
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem twist_one (ℓ : S) (P : MvPolynomial S K) : twist ℓ 1 P = P := by
  rw [twist, show Function.update (1 : S → K) ℓ 1 = 1 from Function.update_eq_self ℓ 1, scale_one]

theorem twist_ne_zero (ℓ : S) {ω : K} (hω : ω ≠ 0) {P : MvPolynomial S K} (hP : P ≠ 0) :
    twist ℓ ω P ≠ 0 := by
  intro h
  apply hP
  refine MvPolynomial.ext _ _ fun m => ?_
  have := coeff_twist ℓ ω P m
  rw [h] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hω)

theorem support_twist (ℓ : S) (ω : K) (P : MvPolynomial S K) :
    (twist ℓ ω P).support ⊆ P.support := by
  intro m hm
  rw [mem_support_iff, coeff_twist] at hm
  rw [mem_support_iff]
  exact right_ne_zero_of_mul hm

theorem constantCoeff_twist (ℓ : S) (ω : K) (P : MvPolynomial S K) :
    constantCoeff (twist ℓ ω P) = constantCoeff P := by
  rw [constantCoeff_eq, constantCoeff_eq, coeff_twist]
  simp

/-- Support predicates closed under addition of exponents. -/
def Good (φ : (S →₀ ℕ) → Prop) (P : MvPolynomial S K) : Prop := ∀ m ∈ P.support, φ m

theorem good_mul {φ : (S →₀ ℕ) → Prop} (hadd : ∀ m m', φ m → φ m' → φ (m + m'))
    {P Q : MvPolynomial S K} (hP : Good φ P) (hQ : Good φ Q) : Good φ (P * Q) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
  exact hadd a b (hP a ha) (hQ b hb)

theorem good_one {φ : (S →₀ ℕ) → Prop} (h0 : φ 0) : Good φ (1 : MvPolynomial S K) := by
  intro m hm
  rw [support_one, Finset.mem_singleton] at hm
  rw [hm]
  exact h0

theorem good_prod {φ : (S →₀ ℕ) → Prop} (h0 : φ 0) (hadd : ∀ m m', φ m → φ m' → φ (m + m'))
    {ι : Type} (t : Finset ι) (P : ι → MvPolynomial S K) (h : ∀ i ∈ t, Good φ (P i)) :
    Good φ (∏ i ∈ t, P i) :=
  Finset.prod_induction P (Good φ) (fun _ _ => good_mul hadd) (good_one h0) h

theorem good_pow {φ : (S →₀ ℕ) → Prop} (h0 : φ 0) (hadd : ∀ m m', φ m → φ m' → φ (m + m'))
    {P : MvPolynomial S K} (hP : Good φ P) (n : ℕ) : Good φ (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact good_one h0
  | succ n ih => rw [pow_succ]; exact good_mul hadd ih hP

/-- The norm in the variable `X_ℓ` over the `u`-th roots of unity. -/
def normIn (ℓ : S) (ζ : K) (u : ℕ) (P : MvPolynomial S K) : MvPolynomial S K :=
  ∏ i ∈ Finset.range u, twist ℓ (ζ ^ i) P

theorem dvd_normIn (ℓ : S) (ζ : K) {u : ℕ} (hu : 0 < u) (P : MvPolynomial S K) :
    P ∣ normIn ℓ ζ u P := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  rw [normIn, Finset.prod_range_succ', pow_zero, twist_one]
  exact dvd_mul_left _ _

theorem twist_normIn (ℓ : S) {ζ : K} {u : ℕ} (hζ : ζ ^ u = 1) {P : MvPolynomial S K}
    (hP : P ≠ 0) : twist ℓ ζ (normIn ℓ ζ u P) = normIn ℓ ζ u P := by
  have e : twist ℓ ζ (normIn ℓ ζ u P) = ∏ i ∈ Finset.range u, twist ℓ (ζ ^ (i + 1)) P := by
    rw [normIn, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [twist_twist, pow_succ']
  rw [e]
  apply mul_right_cancel₀ hP
  have h1 := Finset.prod_range_succ' (fun i => twist ℓ (ζ ^ i) P) u
  have h2 := Finset.prod_range_succ (fun i => twist ℓ (ζ ^ i) P) u
  simp only [pow_zero, twist_one, hζ] at h1 h2
  rw [normIn, ← h1, h2]

theorem dvd_of_twist_eq {ℓ : S} {ζ : K} {u : ℕ} (hζ : IsPrimitiveRoot ζ u)
    {N : MvPolynomial S K} (h : twist ℓ ζ N = N) : ∀ m ∈ N.support, u ∣ m ℓ := by
  intro m hm
  apply hζ.dvd_of_pow_eq_one
  have c : (twist ℓ ζ N).coeff m = N.coeff m := by rw [h]
  rw [coeff_twist] at c
  have hm' := mem_support_iff.mp hm
  calc ζ ^ m ℓ = ζ ^ m ℓ * N.coeff m / N.coeff m := by field_simp
    _ = 1 := by rw [c, div_self hm']

/-! ### The norm and the congruence of indices -/

/-- **Norms.** A polynomial with constant term `1` whose exponents satisfy an
additive condition `φ` divides a polynomial with constant term `1` whose
exponents satisfy `φ` and have every entry in `T` divisible by `u`. -/
theorem exists_norm {u : ℕ} (hu : 0 < u) {ζ : K} (hζ : IsPrimitiveRoot ζ u)
    {φ : (S →₀ ℕ) → Prop} (h0 : φ 0) (hadd : ∀ m m', φ m → φ m' → φ (m + m'))
    (T : Finset S) {P : MvPolynomial S K} (hP : constantCoeff P = 1) (hφ : Good φ P) :
    ∃ M : MvPolynomial S K, constantCoeff (P * M) = 1 ∧
      Good (fun m => φ m ∧ ∀ ℓ ∈ T, u ∣ m ℓ) (P * M) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, by rw [mul_one, hP], fun m hm => ⟨hφ m (by rwa [mul_one] at hm), by simp⟩⟩
  | @insert ℓ T _ ih =>
    obtain ⟨M, hM1, hM⟩ := ih
    have ne : P * M ≠ 0 := fun h => by
      rw [h, map_zero] at hM1
      exact zero_ne_one hM1
    obtain ⟨M', hM'⟩ := dvd_normIn ℓ ζ hu (P * M)
    have hg : Good (fun m => φ m ∧ ∀ ℓ ∈ T, u ∣ m ℓ) (normIn ℓ ζ u (P * M)) :=
      good_prod ⟨h0, fun _ _ => dvd_zero u⟩
        (fun m m' h h' => ⟨hadd m m' h.1 h'.1, fun l hl => by
          rw [Finsupp.add_apply]
          exact dvd_add (h.2 l hl) (h'.2 l hl)⟩) _ _
        fun i _ m hm => hM m (support_twist ℓ _ _ hm)
    refine ⟨M * M', ?_, ?_⟩
    · rw [← mul_assoc, ← hM', normIn, map_prod]
      exact Finset.prod_eq_one fun i _ => by rw [constantCoeff_twist, hM1]
    · rw [← mul_assoc, ← hM']
      intro m hm
      obtain ⟨h1, h2⟩ := hg m hm
      refine ⟨h1, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact dvd_of_twist_eq hζ (twist_normIn l hζ.pow_eq_one ne) m hm
      · exact h2 l hl

/-- Monomials without `X_p` whose other exponents are divisible by `φ(p^e)` have
index `≡ 1 (mod p^e)`. -/
theorem index_modEq (hs : PrimeSet S) (p : S) (e : ℕ) {m : S →₀ ℕ} (hp : m p = 0)
    (hu : ∀ ℓ, ℓ ≠ p → Nat.totient (p.val ^ e) ∣ m ℓ) :
    index S m ≡ 1 [MOD p.val ^ e] := by
  unfold index
  apply Finset.prod_induction _ (fun x => x ≡ 1 [MOD p.val ^ e])
  · intro x y hx hy
    simpa using hx.mul hy
  · exact Nat.ModEq.refl 1
  · intro ℓ _
    by_cases h : ℓ = p
    · subst h
      rw [hp, pow_zero]
    · obtain ⟨t, ht⟩ := hu ℓ h
      have cop : Nat.Coprime ℓ.val (p.val ^ e) :=
        Nat.Coprime.pow_right e ((Nat.coprime_primes (hs ℓ ℓ.property) (hs p p.property)).mpr
          (fun h' => h (Subtype.ext h')))
      rw [ht, pow_mul]
      simpa using (Nat.ModEq.pow_totient cop).pow t

theorem pow_modEq {a : K} {n k l : ℕ} (h : a ^ n = 1) (hk : k ≡ l [MOD n]) : a ^ k = a ^ l := by
  rw [← Nat.mod_add_div k n, ← Nat.mod_add_div l n, pow_add, pow_add, pow_mul, pow_mul, h,
    one_pow, one_pow, show k % n = l % n from hk]

theorem pow_index_of_le (p : S) {e : ℕ} {η : K} (hη : η ^ (p.val ^ e) = 1)
    {m : S →₀ ℕ} (hm : e ≤ m p) : η ^ index S m = 1 := by
  have d : p.val ^ e ∣ index S m :=
    (pow_dvd_pow p.val hm).trans (Finset.dvd_prod_of_mem (fun s : S => s.val ^ m s) (mem_univ p))
  obtain ⟨t, ht⟩ := d
  rw [ht, pow_mul, hη, one_pow]

theorem le_of_mem_support_X_pow_mul (p : S) (e : ℕ) (Z : MvPolynomial S K) {m : S →₀ ℕ}
    (hm : m ∈ (X p ^ e * Z).support) : e ≤ m p := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul'] at hm
  by_contra h
  apply hm
  have hle : ¬ Finsupp.single p e ≤ m := fun hle => h (by simpa using Finsupp.single_le_iff.mp hle)
  simp [hle]

/-! ### Lemma `rotdiff`(1) -/

/-- **Rotated differences for `Q = (A - cX_p)^a`.** Let `A` have constant term `1`
and no `X_p`, let `η^{p^e} = 1`, and let `Q(V) G` be an admissible right-hand
side. Then `G(ηz) - G(z)` satisfies `N(V)(G(ηz) - G(z)) = R'` with `R'` admissible
for some `N` with constant term `1` and no `X_p`. -/
theorem rotdiff_general (hs : PrimeSet S) (p : S) {A : MvPolynomial S K}
    (hA : constantCoeff A = 1) (hAp : ∀ m ∈ A.support, m p = 0) (c : K) (a e : ℕ) {η : K}
    (hη : η ^ (p.val ^ e) = 1) {G : Series} (hz : PowerSeries.constantCoeff G = 0)
    (hQ : AllowedRHS (applyOp S ((A - C c * X p) ^ a) G)) :
    ∃ N : MvPolynomial S K, constantCoeff N = 1 ∧ (∀ m ∈ N.support, m p = 0) ∧
      AllowedRHS (applyOp S N (PowerSeries.rescale η G - G)) := by
  set u := Nat.totient (p.val ^ e) with hu
  have upos : 0 < u := Nat.totient_pos.mpr (pow_pos (hs p p.property).pos e)
  have : NeZero u := ⟨upos.ne'⟩
  obtain ⟨ζ, hζ⟩ := (enoughK u).prim
  obtain ⟨M, hM1, hM⟩ := exists_norm upos hζ (φ := fun m => m p = 0) rfl
    (fun m m' h h' => by rw [Finsupp.add_apply, h, h']) (Finset.univ.erase p) hA hAp
  set Y := C c * X p with hY
  set H₀ := ∑ i ∈ Finset.range e, A ^ i * Y ^ (e - 1 - i) with hH₀
  have g : H₀ * (A - Y) = A ^ e - Y ^ e := geom_sum₂_mul A Y e
  have E1 : (A - Y) ^ a * H₀ ^ a = (A ^ e - Y ^ e) ^ a := by rw [← mul_pow, mul_comm, g]
  obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (A ^ e - Y ^ e) (A ^ e) a
  have hYe : Y ^ e = C (c ^ e) * X p ^ e := by rw [hY, mul_pow, map_pow]
  set N := (A * M) ^ (e * a) with hN
  set J := X p ^ e * (-(C (c ^ e)) * k * M ^ (e * a)) with hJ
  have eq : (A - Y) ^ a * (H₀ ^ a * M ^ (e * a)) = N + J := by
    rw [hN, hJ]
    linear_combination (M ^ (e * a)) * E1 + (M ^ (e * a)) * hk + (-(M ^ (e * a) * k)) * hYe
  have goodN : Good (fun m => m p = 0 ∧ ∀ ℓ ∈ Finset.univ.erase p, u ∣ m ℓ) N :=
    good_pow ⟨rfl, fun _ _ => dvd_zero u⟩
      (fun m m' h h' => ⟨by rw [Finsupp.add_apply, h.1, h'.1], fun l hl => by
        rw [Finsupp.add_apply]
        exact dvd_add (h.2 l hl) (h'.2 l hl)⟩) hM _
  refine ⟨N, by rw [hN, map_pow, hM1, one_pow], fun m hm => (goodN m hm).1, ?_⟩
  refine rotated hs hz _ hQ (pow_pos (hs p p.property).pos e) hη _ N J eq ?_ ?_
  · intro m hm
    obtain ⟨h1, h2⟩ := goodN m hm
    have := index_modEq hs p e h1 fun l hl => h2 l (Finset.mem_erase.mpr ⟨hl, mem_univ l⟩)
    rw [pow_modEq hη this, pow_one]
  · intro m hm
    exact pow_index_of_le p hη (le_of_mem_support_X_pow_mul p e _ hm)

/-- **Rotated differences for `Q = (1 - Σ_s w_s X_s)^a`.** -/
theorem rotdiff_weights (hs : PrimeSet S) (p : S) (w : S → K) (a e : ℕ) {η : K}
    (hη : η ^ (p.val ^ e) = 1) {G : Series} (hz : PowerSeries.constantCoeff G = 0)
    (hQ : AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a) G)) :
    ∃ N : MvPolynomial S K, constantCoeff N = 1 ∧ (∀ m ∈ N.support, m p = 0) ∧
      AllowedRHS (applyOp S N (PowerSeries.rescale η G - G)) := by
  set A : MvPolynomial S K := 1 - ∑ s ∈ Finset.univ.erase p, C (w s) * X s with hA
  have split : (1 - ∑ s, C (w s) * X s : MvPolynomial S K) = A - C (w p) * X p := by
    rw [hA, ← Finset.add_sum_erase _ _ (mem_univ p)]
    ring
  have hA1 : constantCoeff A = 1 := by simp [hA]
  have hAp : ∀ m ∈ A.support, m p = 0 := by
    intro m hm
    by_contra h
    apply mem_support_iff.mp hm
    have m0 : m ≠ 0 := fun e => h (by rw [e]; rfl)
    have e2 : ∀ s ∈ Finset.univ.erase p, (C (w s) * X s : MvPolynomial S K).coeff m = 0 := by
      intro s hs
      rw [coeff_C_mul, coeff_X]
      have hsm : Finsupp.single s 1 ≠ m := by
        intro hsm
        apply h
        rw [← hsm, Finsupp.single_apply]
        simp [Finset.ne_of_mem_erase hs]
      simp [hsm]
    rw [hA, coeff_sub, coeff_sum, Finset.sum_eq_zero e2, coeff_one]
    simp [Ne.symm m0]
  rw [split] at hQ
  exact rotdiff_general hs p hA1 hAp (w p) a e hη hz hQ

/-! ### Euler derivatives -/

theorem constantCoeff_euler (k : ℕ) (f : Series) :
    PowerSeries.constantCoeff (euler k f) = 0 ↔ PowerSeries.constantCoeff f = 0 ∨ k ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeffEuler, eulerLet,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne']

theorem euler_zero_coeff (k : ℕ) {f : Series} (hz : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (euler k f) = 0 :=
  (constantCoeff_euler k f).mpr (Or.inl hz)

theorem euler_add (k : ℕ) (f g : Series) : euler k (f + g) = euler k f + euler k g := by
  ext n
  simp only [coeffEuler, map_add, mul_add]

theorem euler_smul (k : ℕ) (c : K) (f : Series) : euler k (c • f) = c • euler k f := by
  ext n
  simp only [coeffEuler, map_smul, smul_eq_mul]
  rw [mul_left_comm]

theorem euler_zero (k : ℕ) : euler k (0 : Series) = 0 := by
  ext n
  simp only [coeffEuler, map_zero, mul_zero]

/-- `θ^k` preserves the space of finite sums of dilated seeds, hence admissible
right-hand sides. -/
theorem euler_mem (k : ℕ) {f : Series} (hf : f ∈ seedSpace) : euler k f ∈ seedSpace := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, hd, b, rfl⟩ := h
    rw [eulerDilate]
    refine seedSpace.smul_mem _ (dilateMem hd ?_)
    have e := I4Base.Operators.eulerSeed k b
    rw [basisSeed, basisSeed] at e
    rw [e]
    exact seedMem _
  | zero => rw [euler_zero]; exact seedSpace.zero_mem
  | add x y _ _ hx hy => rw [euler_add]; exact seedSpace.add_mem hx hy
  | smul c x _ hx => rw [euler_smul]; exact seedSpace.smul_mem c hx

theorem euler_allowed (k : ℕ) {R : Series} (hR : AllowedRHS R) : AllowedRHS (euler k R) :=
  seedSpaceAllowed (euler_mem k (rationalSeedSpace hR))

/-- `θ^k Q(V) = Q_k(V) θ^k` with `Q_k(X) = Q(1^k X_1, ..., s^k X_s, ...)`. -/
theorem euler_applyOp (hs : PrimeSet S) (k : ℕ) (P : MvPolynomial S K) {f : Series}
    (hz : PowerSeries.constantCoeff f = 0) :
    euler k (applyOp S P f) =
      applyOp S (I4Base.Operators.eulerPolynomial S k P) (euler k f) := by
  rw [← operateRow_polynomial hs P hz, I4Base.Operators.eulerOperate,
    I4Base.Operators.eulerPolynomial_coe, operateRow_polynomial hs _ (euler_zero_coeff k hz)]

theorem eulerPolynomial_den (k a : ℕ) (w : S → K) :
    I4Base.Operators.eulerPolynomial S k ((1 - ∑ s, C (w s) * X s) ^ a) =
      (1 - ∑ s, C ((s.val : K) ^ k * w s) * X s) ^ a := by
  simp only [map_pow, map_sub, map_one, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq,
    I4Base.Operators.eulerWeight]
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  ring1

/-- **Lemma `rotdiff`(1)**, for any alphabet of primes, any weights and any
admissible right-hand side. Let `F(0) = 0` and let `(1 - Σ_s w_s V_s)^a F` be an
admissible right-hand side (for `F_a`: `S = {2,3,5}`, `w = 1`, right-hand side
`z/(1-z)`, see `allowed_geom`). Let `p ∈ S` and `η^{p^e} = 1`. For every `k` the
rotated difference `D(z) = (θ^k F)(ηz) - (θ^k F)(z)` satisfies `N(V) D = R'` with
`R'` admissible and `N` a polynomial with constant term `1` in the variables
`X_ℓ`, `ℓ ≠ p`. -/
theorem rotdiff (hs : PrimeSet S) (p : S) (w : S → K) (a k e : ℕ) {η : K}
    (hη : η ^ (p.val ^ e) = 1) {F : Series} (hz : PowerSeries.constantCoeff F = 0)
    (hF : AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a) F)) :
    ∃ N : MvPolynomial S K, constantCoeff N = 1 ∧ (∀ m ∈ N.support, m p = 0) ∧
      AllowedRHS (applyOp S N (PowerSeries.rescale η (euler k F) - euler k F)) := by
  have h := euler_allowed k hF
  rw [euler_applyOp hs k _ hz, eulerPolynomial_den] at h
  exact rotdiff_weights hs p _ a e hη (euler_zero_coeff k hz) h

/-- The rotated difference lies in `𝓕` (it solves an equation over `S`). -/
theorem rotdiff_solution (hs : PrimeSet S) (p : S) (w : S → K) (a k e : ℕ) {η : K}
    (hη : η ^ (p.val ^ e) = 1) {F : Series} (hz : PowerSeries.constantCoeff F = 0)
    (hF : AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a) F)) :
    SolutionOn S (PowerSeries.rescale η (euler k F) - euler k F) := by
  obtain ⟨N, hN1, -, hN⟩ := rotdiff hs p w a k e hη hz hF
  refine ⟨hs, ?_, N, fun h => by rw [h, map_zero] at hN1; exact zero_ne_one hN1, hN⟩
  rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]

/-- The right-hand side `z/(1-z)` of the equation of `F_a` is admissible. -/
theorem allowed_geom : AllowedRHS (PowerSeries.mk fun n => if n = 0 then (0 : K) else 1) := by
  refine ⟨by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply], Polynomial.X,
    1 - Polynomial.X, ⟨by simp, ?_⟩, ?_⟩
  · ext n
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul, map_sub]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_X]
      rcases n with _ | n <;> simp
  · intro z hz
    refine ⟨1, one_pos, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at hz
    rw [pow_one]
    exact (sub_eq_zero.mp hz).symm

end

end CandidateI.RotDiff
