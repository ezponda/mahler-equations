import MixedPoles

/-!
The forcing term of Article II, Theorem 5.6. A polynomial is represented
by its finite support and its nonzero coefficients. Only a positive leading
degree matters. The largest site has a pole of its own. This supplies both
pole hypotheses of MixedPoles.exclusion, after the curve lemma.
-/

namespace BetaII.Lambert
open II106 II174 II175 Polynomial Finset
variable {K : Type} [Field K] {q l : ℕ}

noncomputable def seed (K : Type) [Field K] (m : ℕ) : RatFunc K :=
  embed K (X ^ m) / embed K (1 - X ^ m)

private theorem data {m : ℕ} (hm : 0 < m) (x : Kˣ) :
    seed K m ≠ 0 ∧
    ord (seed K m) x = -(((1-X^m : Polynomial K).rootMultiplicity (x : K)) : ℚ) := by
  have hn : (X^m : Polynomial K) ≠ 0 := pow_ne_zero m X_ne_zero
  have hd : (1-X^m : Polynomial K) ≠ 0 := by
    intro h
    have := congrArg (eval (0 : K)) h
    simp [hm.ne'] at this
  have hz : ¬(X^m : Polynomial K).IsRoot (x : K) := by
    simp [IsRoot.def, pow_ne_zero m x.ne_zero]
  unfold seed
  refine ⟨div_ne_zero ((map_ne_zero_iff (embed K) embInj).mpr hn)
    ((map_ne_zero_iff (embed K) embInj).mpr hd), ?_⟩
  rw [ord_frac _ _ hn hd, rootMultiplicity_eq_zero hz, Nat.cast_zero, zero_sub]

theorem pole {m : ℕ} (hm : 0 < m) (x : Kˣ) (hx : x^m = 1) :
    ord (seed K m) x < 0 := by
  have hd : (1-X^m : Polynomial K) ≠ 0 := by
    intro h
    have := congrArg (eval (0 : K)) h
    simp [hm.ne'] at this
  have hr : (1-X^m : Polynomial K).IsRoot (x : K) := by
    have he : (x : K)^m = 1 := by simpa using congrArg (fun y : Kˣ => (y : K)) hx
    simp [IsRoot.def, he]
  rw [(data hm x).2, neg_lt_zero]
  exact_mod_cast (rootMultiplicity_pos hd).mpr hr

theorem regular {m : ℕ} (hm : 0 < m) (x : Kˣ) (hx : ¬orderOf x ∣ m) :
    ord (seed K m) x = 0 := by
  have hr : ¬(1-X^m : Polynomial K).IsRoot (x : K) := by
    intro h
    have he : 1 - (x : K)^m = 0 := by simpa [IsRoot.def] using h
    exact hx (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using
      (sub_eq_zero.mp he).symm)))
  rw [(data hm x).2, rootMultiplicity_eq_zero hr, Nat.cast_zero, neg_zero]

private theorem term (c : K) (hc : c ≠ 0) (g : RatFunc K) (ng : g ≠ 0)
    (x : Kˣ) (n : ℕ) :
    ord (rf (Polynomial.C c) * g^n) x = (n:ℚ) * ord g x := by
  have h : rf (Polynomial.C c) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (by simpa using hc)
  have z : ¬(Polynomial.C c).IsRoot (x : K) := by simp [IsRoot.def,hc]
  rw [ord_mul _ _ h (pow_ne_zero _ ng), ordRF, rootMultiplicity_eq_zero z,
      ord_pow _ ng, Nat.cast_zero, zero_add]

private theorem sum_bound {s : Finset ℕ} {a : ℕ → RatFunc K} {x : Kˣ}
    {t : ℚ} (ht : t ≤ 0) (h : ∀ i ∈ s, t ≤ ord (a i) x) :
    t ≤ ord (∑ i ∈ s, a i) x := by
  induction s using Finset.induction_on with
  | empty => simpa [ordZero] using ht
  | @insert i s hi ih =>
    rw [sum_insert hi]
    by_cases hz : a i + ∑ j ∈ s, a j = 0
    · rwa [hz, ordZero]
    exact (le_min (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))).trans (sumLe hz)

noncomputable def row (m : ℕ) (s : Finset ℕ) (c : ℕ → K) : RatFunc K :=
  ∑ i ∈ s, rf (Polynomial.C (c i)) * (seed K m)^i

theorem regularRow {m : ℕ} (hm : 0 < m) {s : Finset ℕ} {c : ℕ → K}
    (hc : ∀ i ∈ s, c i ≠ 0) (x : Kˣ) (hx : ¬orderOf x ∣ m) :
    0 ≤ ord (row m s c) x := by
  apply sum_bound le_rfl
  intro i hi
  rw [term _ (hc i hi) _ (data hm x).1, regular hm x hx, mul_zero]

theorem poleRow {m : ℕ} (hm : 0 < m) {s : Finset ℕ} {c : ℕ → K}
    (hc : ∀ i ∈ s, c i ≠ 0) (hs : ∃ i ∈ s, 0 < i)
    (x : Kˣ) (hx : x^m = 1) : ord (row m s c) x < 0 := by
  obtain ⟨i, hi, hpos⟩ := hs
  have ne : s.Nonempty := ⟨i, hi⟩
  let d := s.max' ne
  have hd : d ∈ s := s.max'_mem ne
  have dp : 0 < d := hpos.trans_le (le_max' _ _ hi)
  have v := pole hm x hx
  let a := fun i => rf (Polynomial.C (c i)) * seed K m ^ i
  have val (j) (hj : j ∈ s) : ord (a j) x = j * ord (seed K m) x :=
    term _ (hc j hj) _ (data hm x).1 _ _
  have lt : ord (a d) x < 0 := by
    rw [val d hd]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr dp) v
  have lo : (↑(d-1) : ℚ) * ord (seed K m) x ≤ ord (∑ j ∈ s.erase d, a j) x := by
    apply sum_bound (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) v.le)
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have le : j ≤ d := le_max' _ _ hj
    rw [val j hj]
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (show j ≤ d-1 by omega)) v.le
  have sm : ord (a d) x < ord (∑ j ∈ s.erase d, a j) x := by
    rw [val d hd]
    exact (mul_lt_mul_of_neg_right (Nat.cast_lt.mpr (Nat.sub_lt dp Nat.one_pos)) v).trans_le lo
  change ord (∑ j ∈ s, a j) x < 0
  rw [← add_sum_erase _ a hd, domAdd lt sm]
  exact lt

theorem noSolution [IsAlgClosed K] (M : Finset ℕ) (ne : M.Nonempty)
    (s : ℕ → Finset ℕ) (c : ℕ → ℕ → K)
    (sites : ∀ m ∈ M, 0 < m ∧ (m:K) ≠ 0 ∧ ¬q ∣ m)
    (active : ∀ m ∈ M, (∃ i ∈ s m, 0 < i) ∧ (∀ i ∈ s m, c m i ≠ 0))
    {A B : Polynomial K} {f : RatFunc K}
    (hq : 1 < q) (qn : (q : K) ≠ 0) (hl : 1 < l)
    (an : A ≠ 0) (bn : B ≠ 0)
    (top : ∀ y : Kˣ, q ∣ orderOf y → B.eval (y : K) ≠ 0)
    (eq : f - (rf A * sig q f + rf B * (sig q f)^l) =
      ∑ m ∈ M, row m (s m) (c m)) : False := by
  let d := M.max' ne
  have hd : d ∈ M := M.max'_mem ne
  obtain ⟨dp,dn,_⟩ := sites d hd
  let : NeZero d := ⟨dp.ne'⟩
  let : NeZero (d:K) := ⟨dn⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  let x := Units.mk0 z (hz.ne_zero dp.ne')
  have prim : IsPrimitiveRoot x d := IsPrimitiveRoot.coe_units_iff.mp hz
  have ox : orderOf x = d := (IsPrimitiveRoot.orderOf x).unique prim
  let a := fun m => row m (s m) (c m)
  apply MixedPoles.exclusion hq qn hl an bn top _ _ eq
  · refine ⟨x, by rwa [ox], ?_⟩
    have neg : ord (a d) x < 0 :=
      poleRow dp (active d hd).2 (active d hd).1 x prim.pow_eq_one
    have reg : 0 ≤ ord (∑ j ∈ M.erase d, a j) x := by
      apply sum_bound le_rfl
      intro m hm
      obtain ⟨mn,hm⟩ := mem_erase.mp hm
      apply regularRow (sites m hm).1 (active m hm).2
      rw [ox]
      have hmd : m ≤ d := le_max' _ _ hm
      exact fun dvd => mn (le_antisymm hmd (Nat.le_of_dvd (sites m hm).1 dvd))
    change ord (∑ m ∈ M, a m) x < 0
    rw [← add_sum_erase _ a hd, domAdd neg (neg.trans_le reg)]
    exact neg
  · intro y hy
    apply sum_bound le_rfl
    intro m hm
    exact regularRow (sites m hm).1 (active m hm).2 y
      (fun h => (sites m hm).2.2 (hy.trans h))

end BetaII.Lambert
