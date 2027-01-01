import CandidateII.Bridge.DivisorDescent
import Mathlib.FieldTheory.Separable

/-!
# Proposition 2.4 of Article II (`loc:nonzero`) and the paragraph after it

* `log_solution`: if the class of `ord_y Ā` vanishes, then `q σf - f = θĀ/Ā + n` has a solution
  `f ∈ C(x)` with `n ∈ F_ℓ`. The solution is `f = ∑_y u(y) x/(x - y)`, the logarithmic derivative of the
  function `H = ∏ (x - y)^{u(y)}` of the printed proof; `H` itself is not needed.
* `nonzero_i`, `nonzero_ii`, `nonzero_last`: the two items and the last assertion of Proposition 2.4,
  for every `m ≥ 1`.
* `tests_iff`: in the hypotheses of the Main Theorem the nonvanishing clause of (R1) is redundant.
* `d_ne_zero_of_pair`, `d_ne_zero_of_longer`: (R2)(a), or the longer test, implies `D̄_c ≠ 0`.
* `comparison_same_index`: for one index the classes at distinct sites are not proportional.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open II106 II174 II176 II255 Polynomial

section Log
variable {C : Type} [Field C]

/-- `x/(x - y)`. -/
def simplePole (y : C) : RatFunc C := embed C X / embed C (X - Polynomial.C y)

theorem embed_ne_zero {P : C[X]} (hP : P ≠ 0) : embed C P ≠ 0 :=
  (map_ne_zero_iff _ embInj).mpr hP

theorem logD_mul {A B : C[X]} (hA : A ≠ 0) (hB : B ≠ 0) : logD (A * B) = logD A + logD B := by
  have a := embed_ne_zero hA
  have b := embed_ne_zero hB
  unfold logD
  rw [derivative_mul]
  simp only [map_mul, map_add]
  field_simp

theorem logD_C (c : C) : logD (Polynomial.C c) = 0 := by
  simp [logD]

theorem logD_linear (y : C) : logD (X - Polynomial.C y) = simplePole y := by
  simp [logD, simplePole]

theorem logD_prod (s : Multiset C) :
    logD (s.map (fun y => X - Polynomial.C y)).prod = (s.map simplePole).sum := by
  induction s using Multiset.induction with
  | empty => simpa using logD_C (1 : C)
  | cons a s ih =>
    have h : (s.map (fun y => X - Polynomial.C y)).prod ≠ 0 :=
      (monic_multisetProd_X_sub_C s).ne_zero
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      logD_mul (X_sub_C_ne_zero a) h, ih, logD_linear]

variable [IsAlgClosed C]

/-- The logarithmic derivative of a polynomial is the sum of the simple poles at its roots. -/
theorem logD_eq_sum_roots {A : C[X]} (hA : A ≠ 0) : logD A = (A.roots.map simplePole).sum := by
  conv_lhs => rw [(IsAlgClosed.splits A).eq_prod_roots]
  rw [logD_mul (by simpa using hA) (monic_multisetProd_X_sub_C _).ne_zero, logD_C, zero_add,
    logD_prod]

/-- `S w = ∑_y w(y) x/(x - y)`. -/
def poleSum : (Cˣ →₀ ℤ) →ₗ[ℤ] RatFunc C :=
  Finsupp.linearCombination ℤ (fun y : Cˣ => simplePole (y : C))

variable {q : ℕ}

omit [IsAlgClosed C] in
theorem finitePullInt (hq : 0 < q) (w : Cˣ →₀ ℤ) :
    (Function.support (fun y : Cˣ => w (y ^ q))).Finite := by
  have h := finitePull hq (w.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero)
  refine h.subset (fun y hy => ?_)
  simpa using hy

/-- `(P_q w)(y) = w(y^q)` for integral functions. -/
def pullInt (hq : 0 < q) : (Cˣ →₀ ℤ) →ₗ[ℤ] (Cˣ →₀ ℤ) where
  toFun w := Finsupp.ofSupportFinite _ (finitePullInt hq w)
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl

omit [IsAlgClosed C] in
theorem pullInt_apply (hq : 0 < q) (w : Cˣ →₀ ℤ) (y : Cˣ) : pullInt hq w y = w (y ^ q) := rfl

omit [IsAlgClosed C] in
/-- `S w` as a sum over any finite set containing the support. -/
theorem poleSum_eq (w : Cˣ →₀ ℤ) (s : Finset Cˣ) (hs : w.support ⊆ s) :
    poleSum w = ∑ y ∈ s, w y • simplePole (y : C) := by
  rw [poleSum, Finsupp.linearCombination_apply]
  exact Finsupp.sum_of_support_subset w hs _ (by simp)

/-- `q σ(x/(x-y)) = ∑_{z^q = y} x/(x-z)`, since `x^q - y` is separable. -/
theorem sub_simplePole {l : ℕ} [Fact l.Prime] [CharP C l] (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (y : Cˣ) : (q : RatFunc C) * sub C (show 0 < q by omega) (simplePole (y : C)) =
      poleSum (pullInt (show 0 < q by omega) (Finsupp.single y 1)) := by
  classical
  have q0 : 0 < q := by omega
  have qn : (q : C) ≠ 0 := fun h0 => (Fact.out : l.Prime).coprime_iff_not_dvd.mp hql.symm
    ((CharP.cast_eq_zero_iff C l q).mp h0)
  have hP : (X ^ q - Polynomial.C (y : C)) ≠ 0 := X_pow_sub_C_ne_zero q0 _
  have hx : expand C q (X - Polynomial.C (y : C)) = X ^ q - Polynomial.C (y : C) := by simp
  have h1 := chain q0 (X - Polynomial.C (y : C))
  rw [logD_linear, hx, logD_eq_sum_roots hP] at h1
  rw [← h1]
  have nd : (X ^ q - Polynomial.C (y : C)).roots.Nodup :=
    nodup_roots (separable_X_pow_sub_C (y : C) qn y.ne_zero)
  let w := pullInt q0 (Finsupp.single y 1)
  have hw (z : Cˣ) : w z = if z ^ q = y then 1 else 0 := by
    change (Finsupp.single y 1 : Cˣ →₀ ℤ) (z ^ q) = _
    rw [Finsupp.single_apply]
    simp only [eq_comm]
  rw [poleSum_eq w w.support subset_rfl]
  have e1 : ((X ^ q - Polynomial.C (y : C)).roots.map simplePole).sum =
      ∑ r ∈ (X ^ q - Polynomial.C (y : C)).roots.toFinset, simplePole r := by
    rw [Finset.sum, Multiset.toFinset_val, nd.dedup]
  rw [e1]
  symm
  refine Finset.sum_bij (fun (z : Cˣ) _ => (z : C)) ?_ ?_ ?_ ?_
  · intro z hz
    have h0 := Finsupp.mem_support_iff.mp hz
    rw [hw] at h0
    have h2 : z ^ q = y := by
      by_contra hne
      exact h0 (ite_eq_right hne)
    rw [Multiset.mem_toFinset, mem_roots hP]
    simp [IsRoot, ← h2]
  · intro a _ b _ h
    exact Units.ext h
  · intro r hr
    rw [Multiset.mem_toFinset, mem_roots hP] at hr
    have h2 : r ^ q = y := by simpa [IsRoot, sub_eq_zero] using hr
    have r0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow q0.ne'] at h2
      exact y.ne_zero h2.symm
    refine ⟨Units.mk0 r r0, ?_, rfl⟩
    rw [Finsupp.mem_support_iff, hw, ite_eq_left (Units.ext (by simpa using h2))]
    exact one_ne_zero
  · intro z hz
    have h0 := Finsupp.mem_support_iff.mp hz
    rw [hw] at h0 ⊢
    have h2 : z ^ q = y := by
      by_contra hne
      exact h0 (ite_eq_right hne)
    rw [ite_eq_left h2, one_smul]

/-- `q σ(S w) = S(P_q w)`. -/
theorem sub_poleSum {l : ℕ} [Fact l.Prime] [CharP C l] (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (w : Cˣ →₀ ℤ) : (q : RatFunc C) * sub C (show 0 < q by omega) (poleSum w) =
      poleSum (pullInt (show 0 < q by omega) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, mul_add, ha, hb, map_add, map_add]
  | single y n =>
    have e : (Finsupp.single y n : Cˣ →₀ ℤ) = n • Finsupp.single y 1 := by simp
    rw [e, map_smul, map_zsmul, mul_smul_comm, map_smul, map_smul, ← sub_simplePole hq hql y]
    congr 2
    simp [poleSum]

/-- **The logarithmic equation at the site one.** If the class of the divisor of `A` on `C^×` vanishes,
then `q σf - f = θA/A + n` has a solution `f ∈ C(x)` with `n ∈ F_ℓ`. -/
theorem log_solution {l : ℕ} [Fact l.Prime] [CharP C l] (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    {A : C[X]} (hA : A ≠ 0) (h : cob q (fun y : Cˣ => (A.rootMultiplicity (y : C) : ℚ))) :
    ∃ (n : Fin l) (f : RatFunc C), (q : RatFunc C) * sig q f - f = logD A + (n.val : RatFunc C) := by
  classical
  have q0 : 0 < q := by omega
  obtain ⟨u, hu⟩ := h
  have hint := integral_of_cob hq hql u (fun y => ⟨A.rootMultiplicity (y : C), by
    rw [← hu y]; simp⟩)
  choose v hv using hint
  let w : Cˣ →₀ ℤ := u.mapRange (fun r => r.num) (by simp)
  have hw (y : Cˣ) : (w y : ℚ) = u y := by
    change ((u y).num : ℚ) = u y
    rw [hv y, Rat.num_intCast]
  have key (y : Cˣ) : (pullInt q0 w - w) y = (A.roots.count (y : C) : ℤ) := by
    have h1 := hu y
    dsimp only at h1
    rw [← hw, ← hw] at h1
    rw [Finsupp.sub_apply, pullInt_apply, count_roots]
    exact_mod_cast h1.symm
  have pole0 : simplePole (0 : C) = 1 := by
    rw [simplePole, map_zero, sub_zero]
    exact div_self (embed_ne_zero X_ne_zero)
  have main : logD A = (A.roots.count 0 : RatFunc C) + poleSum (pullInt q0 w - w) := by
    rw [logD_eq_sum_roots hA, Finset.sum_multiset_map_count]
    have e0 : ∑ r ∈ A.roots.toFinset, A.roots.count r • simplePole r =
        ∑ r ∈ insert 0 A.roots.toFinset, A.roots.count r • simplePole r := by
      refine Finset.sum_subset (Finset.subset_insert _ _) (fun r _ hr => ?_)
      rw [Multiset.count_eq_zero_of_notMem (fun h => hr (Multiset.mem_toFinset.mpr h)), zero_smul]
    rw [e0, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), pole0]
    congr 1
    · simp
    rw [poleSum_eq _ _ subset_rfl]
    symm
    refine Finset.sum_bij_ne_zero (fun (z : Cˣ) _ _ => (z : C)) ?_ ?_ ?_ ?_
    · intro z hz _
      have h0 := Finsupp.mem_support_iff.mp hz
      rw [key] at h0
      refine Finset.mem_erase.mpr ⟨z.ne_zero, Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ?_)⟩
      by_contra hne
      exact h0 (by rw [Multiset.count_eq_zero_of_notMem hne]; rfl)
    · intro a _ _ b _ _ h
      exact Units.ext h
    · intro r hr hne
      have hr0 := (Finset.mem_erase.mp hr).1
      have hr1 := Multiset.mem_toFinset.mp (Finset.mem_of_mem_insert_of_ne (Finset.mem_erase.mp hr).2 hr0)
      refine ⟨Units.mk0 r hr0, ?_, ?_, rfl⟩
      · rw [Finsupp.mem_support_iff, key]
        exact_mod_cast (Multiset.count_pos.mpr hr1).ne'
      · rw [key, natCast_zsmul]
        exact hne
    · intro z _ _
      rw [key, natCast_zsmul]
  let n : ZMod l := -(A.roots.count 0 : ZMod l)
  have hn : ((n.val : ℕ) : RatFunc C) = -(A.roots.count 0 : RatFunc C) := by
    have : CharP (RatFunc C) l := charP_of_injective_algebraMap (algebraMap C (RatFunc C)).injective l
    have h1 : ((n.val + A.roots.count 0 : ℕ) : RatFunc C) = 0 := by
      rw [CharP.cast_eq_zero_iff (RatFunc C) l, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact neg_add_cancel _
    rw [Nat.cast_add] at h1
    exact eq_neg_of_add_eq_zero_left h1
  refine ⟨⟨n.val, ZMod.val_lt n⟩, poleSum w, ?_⟩
  rw [II254.sig q0, sub_poleSum hq hql, main, map_sub, hn]
  ring

end Log

/-! ### Proposition 2.4 -/

section Prop24
variable {l q : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
  {C : Type} [Field C] [CharP C l] [IsAlgClosed C]

/-- The logarithmic equation (R2)(b) at the index `i`. -/
def LogTest (C : Type) [Field C] (t : Data l q I G) (i : I) : Prop :=
  ∀ n : Fin l, ¬ ∃ f : RatFunc C, (q : RatFunc C) * sig q f - f =
    rf (X * derivative (red C (t.A i))) / rf (red C (t.A i)) + (n.val : RatFunc C)

omit hp [CharP C l] [IsAlgClosed C] in
theorem divA_one (i : I) : (divA t i 1 : Cˣ → ℚ) =
    fun y : Cˣ => ((red C (t.A i)).rootMultiplicity (y : C) : ℚ) := by
  funext y
  simp only [divA, pow_one]

omit hp [CharP C l] in
/-- **Proposition 2.4 (i)**, for all `m, m' ≥ 1`. -/
theorem nonzero_i (i : I) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    cob q (divA t i m : Cˣ → ℚ) ↔ cob q (divA t i m' : Cˣ → ℚ) := by
  have e (r : ℕ) : (divA t i r : Cˣ → ℚ) = fun y => (divA t i 1 : Cˣ → ℚ) (y ^ r) := by
    funext y
    simp [divA]
  rw [e m, e m', cob_pow_iff hm, cob_pow_iff hm']

/-- **Proposition 2.4 (ii)**, for every `m ≥ 1`: if the class `[P_m d_i]` vanishes, then
`q σf - f = (θĀ_i/Ā_i)(x^m) + n` has a solution `f ∈ C(x)` for some `n ∈ F_ℓ`. -/
theorem nonzero_ii (hq : 2 ≤ q) (hql : Nat.Coprime q l) (i : I) (hA : red C (t.A i) ≠ 0) {m : ℕ}
    (hm : 0 < m) (h : cob q (divA t i m : Cˣ → ℚ)) :
    ∃ (n : Fin l) (f : RatFunc C), (q : RatFunc C) * sig q f - f =
      sig m (rf (X * derivative (red C (t.A i))) / rf (red C (t.A i))) + (n.val : RatFunc C) := by
  have h1 := (nonzero_i t i hm one_pos).mp h
  rw [divA_one] at h1
  obtain ⟨n, f, hf⟩ := log_solution hq hql hA h1
  have q0 : 0 < q := by omega
  refine ⟨n, sub C hm f, ?_⟩
  rw [II254.sig q0] at hf ⊢
  rw [II254.sig hm, II253.commute q0 hm]
  have h2 := congrArg (sub C hm) hf
  rw [map_sub, map_mul, map_add, map_natCast, map_natCast] at h2
  exact h2

/-- **Proposition 2.4, last assertion**: (R2)(b) implies `[P_m d_i] ≠ 0` for every `m ≥ 1`. -/
theorem nonzero_last (hq : 2 ≤ q) (hql : Nat.Coprime q l) (i : I) (hA : red C (t.A i) ≠ 0)
    (hR : LogTest C t i) {m : ℕ} (hm : 0 < m) : ¬ cob q (divA t i m : Cˣ → ℚ) := by
  intro h
  have h1 := (nonzero_i t i hm one_pos).mp h
  rw [divA_one] at h1
  obtain ⟨n, f, hf⟩ := log_solution hq hql hA h1
  exact hR n ⟨f, hf⟩

/-! ### The hypotheses of the Main Theorem without the nonvanishing clause -/

/-- The hypotheses `II106.tests` without the first clause of (R1). -/
def reducedTests (C : Type) [Field C] (t : Data l q I G) : Prop :=
  (∀ i, red C (t.A i) * red C (t.B i) * red C (t.D i) ≠ 0) ∧
  (∀ i m j n, valid l q m → valid l q n → (i, m) ≠ (j, n) →
    ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)) ∧
  ∀ i, let A := rf (red C (t.A i))
       let B := rf (red C (t.B i))
       let D := rf (red C (t.D i))
       (¬ ∃ u v : RatFunc C, sig q u - u = D / A ∧
         sig q v - A ^ (l - 1) * v = B / A * (u - (sig q u) ^ l)) ∧
       LogTest C t i ∧
       (∀ s : Finset (G i), ∀ r : G i → C, (∃ g ∈ s, r g ≠ 0) →
         ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
          f - A * sig q f - B * (sig q f) ^ l =
          ∑ g ∈ s, rf (Polynomial.C (r g) * red C (t.p i g)) /
            rf ((1 - X ^ (t.a i g)) ^ (t.b i g)))

/-- The nonvanishing clause of (R1) is redundant in the hypotheses of the Main Theorem. -/
theorem tests_iff (hq : 2 ≤ q) (hql : Nat.Coprime q l) : tests C t ↔ reducedTests C t := by
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    refine ⟨h1, fun i m hm => ?_, h3, h4⟩
    have hA : red C (t.A i) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h1 i))
    exact nonzero_last t hq hql i hA (h4 i).2.1 hm.1

omit hp [CharP C l] [IsAlgClosed C] in
/-- (R2)(a) implies `D̄_i ≠ 0`: for `D̄_i = 0` the pair has the solution `u = v = 0`. -/
theorem d_ne_zero_of_pair (hl : l ≠ 0) (hq : 0 < q) (i : I)
    (h : ¬ ∃ u v : RatFunc C, sig q u - u = rf (red C (t.D i)) / rf (red C (t.A i)) ∧
      sig q v - rf (red C (t.A i)) ^ (l - 1) * v =
        rf (red C (t.B i)) / rf (red C (t.A i)) * (u - (sig q u) ^ l)) :
    red C (t.D i) ≠ 0 := by
  intro h0
  have z : sig q (0 : RatFunc C) = 0 := by rw [II254.sig hq, map_zero]
  exact h ⟨0, 0, by simp [z, h0, rf], by simp [z, hl]⟩

omit hp [CharP C l] [IsAlgClosed C] in
/-- The longer test (`ext:chain-test`) with any `h` also implies `D̄_i ≠ 0`: for `D̄_i = 0` the system
`σu_0 - u_0 = D̄/Ā`, `σu_r - Ā^(ℓ^r-1) u_r = (B̄^(ℓ^(r-1)) u_(r-1) - B̄ (σu_(r-1))^ℓ)/Ā`, `1 ≤ r ≤ h`, has the
solution zero. -/
theorem d_ne_zero_of_longer (hl : l ≠ 0) (hq : 0 < q) (i : I) (h : ℕ)
    (no : ¬ ∃ u : Fin (h + 1) → RatFunc C,
      sig q (u 0) - u 0 = rf (red C (t.D i)) / rf (red C (t.A i)) ∧
      ∀ r : Fin h, sig q (u r.succ) - rf (red C (t.A i)) ^ (l ^ (r.val + 1) - 1) * u r.succ =
        (rf (red C (t.B i)) ^ (l ^ r.val) * u r.castSucc -
          rf (red C (t.B i)) * (sig q (u r.castSucc)) ^ l) / rf (red C (t.A i))) :
    red C (t.D i) ≠ 0 := by
  intro h0
  have z : sig q (0 : RatFunc C) = 0 := by rw [II254.sig hq, map_zero]
  exact no ⟨fun _ => 0, by simp [z, h0, rf], fun r => by simp [z, hl]⟩

section Comparison
variable [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]

/-- For one index with nonzero class, the classes at distinct sites are not positively proportional. -/
theorem comparison_same_index (hq : 2 ≤ q) (hql : Nat.Coprime q l) (i : I)
    (h : ¬ cob q (divA t i 1 : Cˣ → ℚ)) {m n : ℕ} (hm : valid l q m) (hn : valid l q n)
    (hmn : m ≠ n) (r : ℚ) (hr : 0 < r) :
    ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t i n y) := by
  have tor (x : Cˣ) : 0 < orderOf x := by
    apply orderOf_pos_iff.mpr
    apply finite_powers.mp
    exact finiteOrbit (l := l) x
  have v1 : valid l q 1 := by simp [valid]
  have hc : canon q (divisor t C i) ≠ 0 := by
    intro h0
    apply h
    have := (canon_one hq hql (divisor t C i) v1).mpr h0
    simpa only [divisor_apply] using this
  have glob : GlobalTest l q (fun _ : Unit => canon q (divisor t C i)) :=
    (compareIff l q tor _).mpr ⟨fun _ => hc, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  intro hcob
  have hp' := canon_pair hq hql (divisor t C i) (divisor t C i) hm hn r
  simp only [divisor_apply] at hp'
  exact glob.2 () m () n hm hn (fun e => hmn (Prod.mk.inj e).2) r hr (hp'.mp hcob)

/-- **Paragraph after Proposition 2.4.** Given `Ā_i ≠ 0` and (R2)(b), condition (R1) is equivalent to its
comparison of distinct indices. -/
theorem r1_iff_distinct (hq : 2 ≤ q) (hql : Nat.Coprime q l) (hA : ∀ i, red C (t.A i) ≠ 0)
    (hR : ∀ i, LogTest C t i) : R1 C t ↔
      ∀ i m j n, valid l q m → valid l q n → i ≠ j →
        ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y) := by
  constructor
  · intro h i m j n hm hn hij
    exact h.2 i m j n hm hn (fun e => hij (Prod.mk.inj e).1)
  · intro h
    refine ⟨fun i m hm => nonzero_last t hq hql i (hA i) (hR i) hm.1, ?_⟩
    intro i m j n hm hn hne
    by_cases hij : i = j
    · subst hij
      exact comparison_same_index t hq hql i (nonzero_last t hq hql i (hA i) (hR i) one_pos) hm hn
        (fun e => hne (by rw [e]))
    · exact h i m j n hm hn hij

/-- For a single index (R2)(b) implies (R1). -/
theorem r1_of_single [Subsingleton I] (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (hA : ∀ i, red C (t.A i) ≠ 0) (hR : ∀ i, LogTest C t i) : R1 C t :=
  (r1_iff_distinct t hq hql hA hR).mpr (fun i _ j _ _ _ hij => absurd (Subsingleton.elim i j) hij)

end Comparison
end Prop24

end CandidateII.Bridge
