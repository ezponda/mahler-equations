import CandidateII.Mixed.ColChart

/-!
# The Witt columns of the constant sites

For a finite set `S` of start sites (prime to `ℓ`, not divisible by `q`) the constant columns are
indexed by the sites `sites S I k` reached from `S` by at most `k` extra letters, with the stable
lengths `II153.len` (they drop by at most one along a letter), and by the positions of the chain.

* `cRow`: the row of (mixed:chain) at a slot, a stable `II159.Row`: input `z/(1-z)`, constant
  polynomials `a`, `b`, `c_d`, `1`.
* `cRow_exec`: the reduced Witt vectors satisfy the truncated Witt equation.

The finiteness of the resulting polynomial map over `C(x)` is in `CandidateII.Mixed.ConstInt`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II150 II151 II156

section Sites

/-- The condition on constant sites: `m ≥ 1`, `q ∤ m`, `ℓ ∤ m`. -/
def SiteOk (l q m : ℕ) : Prop := m ≠ 0 ∧ ¬ q ∣ m ∧ ¬ l ∣ m

theorem siteOk_mul {l q d m : ℕ} (hm : SiteOk l q m) (hd : d ≠ 0 ∧ Nat.Coprime d q ∧ Nat.Coprime d l) :
    SiteOk l q (d * m) :=
  ⟨mul_ne_zero hd.1 hm.1, fun H => hm.2.1 (hd.2.1.symm.dvd_of_dvd_mul_left H),
    fun H => hm.2.2 (hd.2.2.symm.dvd_of_dvd_mul_left H)⟩

theorem siteOk_reach {l q : ℕ} {S A : Finset ℕ} (hS : ∀ a ∈ S, SiteOk l q a)
    (hA : ∀ d ∈ A, d ≠ 0 ∧ Nat.Coprime d q ∧ Nat.Coprime d l) (k n : ℕ)
    (hn : n ∈ II153.sites S A k) : SiteOk l q n := by
  induction k generalizing n with
  | zero => exact hS n hn
  | succ k ih =>
    rw [II153.sites] at hn
    rcases Finset.mem_union.mp hn with h | h
    · exact ih n h
    · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      rw [mul_comm]
      exact siteOk_mul (ih a ha) (hA d hd)

end Sites

section Cols
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L) (hq : 2 ≤ q) {r : ℕ} (Es : Fin r → ConstEq l q)

omit hp in
theorem letter_ok {d : ℕ} (hd : d ∈ allLetters Es) : d ≠ 0 ∧ Nat.Coprime d q ∧ Nat.Coprime d l := by
  obtain ⟨i, -, hd⟩ := Finset.mem_biUnion.mp hd
  exact dvd_letter Es i hd

theorem letter_ne {d : ℕ} (hd : d ∈ allLetters Es) : d ≠ 1 ∧ d ≠ l := by
  obtain ⟨i, -, hd⟩ := Finset.mem_biUnion.mp hd
  refine ⟨((Es i).letters d hd).1.ne', ?_⟩
  rintro rfl
  have h := (dvd_letter Es i hd).2.2
  exact hp.out.one_lt.ne' ((Nat.coprime_self d).mp h)

/-- Slots: a site and a position of the chain. -/
abbrev CSlot (S : Finset ℕ) (k : ℕ) := ↥(II153.sites S (allLetters Es) k) × Fin r

variable (S : Finset ℕ) (hS : ∀ a ∈ S, SiteOk l q a) (k : ℕ)

/-- The enumeration of the slots. -/
def cEnum : Fin (Fintype.card (CSlot Es S k)) ≃ CSlot Es S k := (Fintype.equivFin _).symm

include hS in
omit hp in
theorem cSite_ok (z : CSlot Es S k) : SiteOk l q z.1.val :=
  siteOk_reach hS (fun _ hd => letter_ok Es hd) k _ z.1.property

/-- The Witt columns of the constant sites. -/
def cCols : Columns l j (fun _ : Unit => Fin r) where
  count := Fintype.card (CSlot Es S k)
  block i := ⟨(), (cEnum Es S k i).2⟩
  site i := (cEnum Es S k i).1.val
  order _ := 0
  vpos _ := 0
  wpos _ := 0
  len i := II153.len (cEnum Es S k i).1
  pos := fun _ => Nat.pos_of_ne_zero (cSite_ok Es S hS k _).1
  raw b _ _ := Ser j hq Es b.2
  dim := Fintype.card (Σ i, Fin (II153.len (cEnum Es S k i).1))
  index := (Fintype.equivFin _).symm

theorem cArgument (i : Fin (cCols j hq Es S hS k).count) :
    argument (cCols j hq Es S hS k) i = PowerSeries.expand (cEnum Es S k i).1.val
      (cSite_ok Es S hS k _).1 (Ser j hq Es (cEnum Es S k i).2) := by
  have e : (PowerSeries.mk fun n : ℕ => ((n.choose 0 : ℕ) : II119.base l j) *
      PowerSeries.coeff n (Ser j hq Es (cEnum Es S k i).2)) = Ser j hq Es (cEnum Es S k i).2 := by
    ext n
    rw [PowerSeries.coeff_mk, Nat.choose_zero_right, Nat.cast_one, one_mul]
  exact congrArg (PowerSeries.expand (cEnum Es S k i).1.val (cSite_ok Es S hS k _).1) e

/-- The slot of the child `d m`. -/
def cChild (i : Fin (Fintype.card (CSlot Es S k))) (d : ℕ) : Fin (Fintype.card (CSlot Es S k)) :=
  if h : 1 < II153.len (cEnum Es S k i).1 ∧ d ∈ allLetters Es then
    (cEnum Es S k).symm ((II153.child (cEnum Es S k i).1 h.1 d h.2).choose, (cEnum Es S k i).2)
  else i

omit hp in
theorem cChild_spec (i : Fin (Fintype.card (CSlot Es S k))) {d : ℕ}
    (h : 1 < II153.len (cEnum Es S k i).1) (hd : d ∈ allLetters Es) :
    (cEnum Es S k (cChild Es S k i d)).1.val = d * (cEnum Es S k i).1.val ∧
    II153.len (cEnum Es S k i).1 ≤ II153.len (cEnum Es S k (cChild Es S k i d)).1 + 1 ∧
    (cEnum Es S k (cChild Es S k i d)).2 = (cEnum Es S k i).2 := by
  have hs := (II153.child (cEnum Es S k i).1 h d hd).choose_spec
  rw [cChild, dite_eq_left ⟨h, hd⟩, Equiv.apply_symm_apply]
  exact ⟨hs.1, hs.2, rfl⟩

/-- The slot of the previous position of the chain. -/
def cPrev (i : Fin (Fintype.card (CSlot Es S k))) : Fin (Fintype.card (CSlot Es S k)) :=
  (cEnum Es S k).symm ((cEnum Es S k i).1,
    ⟨(cEnum Es S k i).2.val - 1, (Nat.sub_le _ _).trans_lt (cEnum Es S k i).2.isLt⟩)

omit hp in
theorem cPrev_spec (i : Fin (Fintype.card (CSlot Es S k))) :
    cEnum Es S k (cPrev Es S k i) = ((cEnum Es S k i).1,
      ⟨(cEnum Es S k i).2.val - 1, (Nat.sub_le _ _).trans_lt (cEnum Es S k i).2.isLt⟩) :=
  Equiv.apply_symm_apply _ _

/-- The row of (mixed:chain) at a slot. -/
def cRow (i : Fin (cCols j hq Es S hS k).count) : II159.Row l j (cCols j hq Es S hS k) i where
  A := Fin 3 ⊕ ↥(allLetters Es)
  fin := inferInstance
  seed := if (cEnum Es S k i).2.val = 0 then thB j else 0
  pol := Sum.elim ![Polynomial.C (ratB j (Es (cEnum Es S k i).2).a (aInt Es _)),
      Polynomial.C (ratB j (Es (cEnum Es S k i).2).b (bInt Es _)),
      if 0 < (cEnum Es S k i).2.val then 1 else 0]
    (fun d => Polynomial.C (ratB j (cc Es (cEnum Es S k i).2 d.val) (cc_int Es _ _)))
  branch := Sum.elim ![1, l, 1] (fun d => d.val)
  wire := Sum.elim ![i, i, cPrev Es S k i] (fun d => cChild Es S k i d.val)

theorem cRow_fits (i : Fin (cCols j hq Es S hS k).count) : (cRow j hq Es S hS k i).fits 1 := by
  refine ⟨?_, ?_⟩
  · change ∃ h p : Polynomial (II119.base l j), h.coeff 0 = 1 ∧ h.natDegree ≤ 1 ∧ p.natDegree ≤ 1 ∧
      (h : PowerSeries (II119.base l j)) * (if (cEnum Es S k i).2.val = 0 then thB j else 0) =
        (p : PowerSeries (II119.base l j))
    split
    · refine ⟨1 - Polynomial.X, Polynomial.X, by simp, ?_, Polynomial.natDegree_X_le, ?_⟩
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ Polynomial.natDegree_X_le)
        rw [Polynomial.natDegree_one]
        exact Nat.zero_le _
      · have e : ((1 - Polynomial.X : Polynomial (II119.base l j)) : PowerSeries (II119.base l j)) =
            1 - PowerSeries.X := by
          rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
        rw [e, Polynomial.coe_X]
        exact thB_eq j
    · exact ⟨1, 0, by simp, by simp, by simp, by simp⟩
  · rintro (e | d)
    · fin_cases e
      · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le _)
      · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le _)
      · change (if 0 < (cEnum Es S k i).2.val then (1 : Polynomial (II119.base l j)) else 0).natDegree ≤ 1
        split <;> simp
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le _)

theorem expand_congr {R : Type} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (e : a = b)
    {F G : PowerSeries R} (h : F = G) : PowerSeries.expand a ha F = PowerSeries.expand b hb G := by
  subst e
  rw [h]

/-- The series that a wire of the row stands for. -/
def cTgt (i : Fin (cCols j hq Es S hS k).count) :
    Fin 3 ⊕ ↥(allLetters Es) → PowerSeries (II119.base l j) :=
  Sum.elim ![argument (cCols j hq Es S hS k) i, argument (cCols j hq Es S hS k) i,
      argument (cCols j hq Es S hS k) (cPrev Es S k i)]
    (fun d => PowerSeries.expand (d.val * (cEnum Es S k i).1.val)
      (mul_ne_zero (letter_ok Es d.property).1 (cSite_ok Es S hS k _).1)
      (Ser j hq Es (cEnum Es S k i).2))

theorem cRow_uncut (i : Fin (cCols j hq Es S hS k).count) :
    argument (cCols j hq Es S hS k) i =
      PowerSeries.expand (cEnum Es S k i).1.val (cSite_ok Es S hS k _).1 (cRow j hq Es S hS k i).seed +
      ∑ e : (cRow j hq Es S hS k i).A,
        (II159.scale l ((cRow j hq Es S hS k i).branch e) : PowerSeries (II119.base l j)) *
        PowerSeries.expand (cEnum Es S k i).1.val (cSite_ok Es S hS k _).1
          ((cRow j hq Es S hS k i).pol e : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch e = l then
          PowerSeries.expand l hp.out.ne_zero
            (PowerSeries.expand q (by omega) (cTgt j hq Es S hS k i e))
          else PowerSeries.expand q (by omega) (cTgt j hq Es S hS k i e)) := by
  have m0 := (cSite_ok Es S hS k (cEnum Es S k i)).1
  have q0 : q ≠ 0 := by omega
  have comm : ∀ a b (ha : a ≠ 0) (hb : b ≠ 0) (F : PowerSeries (II119.base l j)),
      PowerSeries.expand a ha (PowerSeries.expand b hb F) =
        PowerSeries.expand b hb (PowerSeries.expand a ha F) := by
    intro a b ha hb F
    rw [← PowerSeries.expand_mul, ← PowerSeries.expand_mul]
    exact expand_congr _ _ (mul_comm _ _) rfl
  have s1 : II159.scale l 1 = 1 := by simp [II159.scale]
  have sl : II159.scale l l = 1 := by simp [II159.scale]
  have sd : ∀ d ∈ allLetters Es, II159.scale l d = l := fun d hd => by
    have h := letter_ne Es hd
    simp [II159.scale, h.1, h.2]
  have l1 : (1 : ℕ) ≠ l := hp.out.ne_one.symm
  have hprev : argument (cCols j hq Es S hS k) (cPrev Es S k i) =
      PowerSeries.expand (cEnum Es S k i).1.val m0 (Ser j hq Es ((cEnum Es S k i).2.val - 1)) := by
    refine (cArgument j hq Es S hS k (cPrev Es S k i)).trans (expand_congr _ _ ?_ ?_)
    · have h := congrArg (fun z : CSlot Es S k => z.1.val) (cPrev_spec Es S k i)
      exact h
    · have h := congrArg (fun z : CSlot Es S k => Ser j hq Es z.2.val) (cPrev_spec Es S k i)
      exact h
  refine Eq.trans ?_ (congrArg (fun X => PowerSeries.expand (cEnum Es S k i).1.val m0
    (cRow j hq Es S hS k i).seed + X) (Fintype.sum_sum_type (fun e : Fin 3 ⊕ ↥(allLetters Es) =>
        (II159.scale l ((cRow j hq Es S hS k i).branch e) : PowerSeries (II119.base l j)) *
        PowerSeries.expand (cEnum Es S k i).1.val m0
          ((cRow j hq Es S hS k i).pol e : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch e = l then
          PowerSeries.expand l hp.out.ne_zero (PowerSeries.expand q q0 (cTgt j hq Es S hS k i e))
          else PowerSeries.expand q q0 (cTgt j hq Es S hS k i e)))).symm)
  rw [Fin.sum_univ_three]
  have e3 : ∀ d : ↥(allLetters Es), (II159.scale l ((cRow j hq Es S hS k i).branch (Sum.inr d)) :
        PowerSeries (II119.base l j)) * PowerSeries.expand (cEnum Es S k i).1.val m0
          ((cRow j hq Es S hS k i).pol (Sum.inr d) : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch (Sum.inr d) = l then
          PowerSeries.expand l hp.out.ne_zero
            (PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inr d)))
          else PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inr d))) =
      PowerSeries.expand q q0 (PowerSeries.expand (cEnum Es S k i).1.val m0
        (PowerSeries.C (ratB j (cc Es (cEnum Es S k i).2 d.val) (cc_int Es _ _)) *
          dilR d.val (Ser j hq Es (cEnum Es S k i).2))) * (l : PowerSeries (II119.base l j)) := by
    intro d
    have hd := letter_ne Es d.property
    change (II159.scale l d.val : PowerSeries (II119.base l j)) *
      PowerSeries.expand (cEnum Es S k i).1.val m0
        ((Polynomial.C (ratB j (cc Es (cEnum Es S k i).2 d.val) (cc_int Es _ _)) :
          Polynomial (II119.base l j)) : PowerSeries (II119.base l j)) *
      (if d.val = l then _ else PowerSeries.expand q q0 (PowerSeries.expand
        (d.val * (cEnum Es S k i).1.val) _ (Ser j hq Es (cEnum Es S k i).2))) = _
    rw [sd _ d.property, ite_eq_right hd.2, Polynomial.coe_C, PowerSeries.expand_C, map_mul, map_mul,
      PowerSeries.expand_C, PowerSeries.expand_C, dilR, dite_eq_right (letter_ok Es d.property).1]
    have e : PowerSeries.expand (cEnum Es S k i).1.val m0 (PowerSeries.expand d.val
        (letter_ok Es d.property).1 (Ser j hq Es (cEnum Es S k i).2)) =
        PowerSeries.expand (d.val * (cEnum Es S k i).1.val)
          (mul_ne_zero (letter_ok Es d.property).1 m0) (Ser j hq Es (cEnum Es S k i).2) := by
      rw [← PowerSeries.expand_mul]
      exact expand_congr _ _ (mul_comm _ _) rfl
    rw [e]
    ring
  rw [Finset.sum_congr rfl (fun d _ => e3 d), ← Finset.sum_mul, ← map_sum, ← map_sum,
    Finset.sum_coe_sort (allLetters Es) (fun d => PowerSeries.C (ratB j (cc Es (cEnum Es S k i).2 d)
      (cc_int Es _ _)) * dilR d (Ser j hq Es (cEnum Es S k i).2))]
  have e0 : (II159.scale l ((cRow j hq Es S hS k i).branch (Sum.inl 0)) :
        PowerSeries (II119.base l j)) * PowerSeries.expand (cEnum Es S k i).1.val m0
          ((cRow j hq Es S hS k i).pol (Sum.inl 0) : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch (Sum.inl 0) = l then
          PowerSeries.expand l hp.out.ne_zero
            (PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 0)))
          else PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 0))) =
      PowerSeries.C (ratB j (Es (cEnum Es S k i).2).a (aInt Es _)) *
        PowerSeries.expand q q0 (argument (cCols j hq Es S hS k) i) := by
    change (II159.scale l 1 : PowerSeries (II119.base l j)) *
      PowerSeries.expand (cEnum Es S k i).1.val m0 ((Polynomial.C (ratB j (Es (cEnum Es S k i).2).a
        (aInt Es _)) : Polynomial (II119.base l j)) : PowerSeries (II119.base l j)) *
      (if 1 = l then _ else PowerSeries.expand q q0 (argument (cCols j hq Es S hS k) i)) = _
    rw [s1, ite_eq_right l1, Polynomial.coe_C, PowerSeries.expand_C, Nat.cast_one, one_mul]
  have e1 : (II159.scale l ((cRow j hq Es S hS k i).branch (Sum.inl 1)) :
        PowerSeries (II119.base l j)) * PowerSeries.expand (cEnum Es S k i).1.val m0
          ((cRow j hq Es S hS k i).pol (Sum.inl 1) : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch (Sum.inl 1) = l then
          PowerSeries.expand l hp.out.ne_zero
            (PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 1)))
          else PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 1))) =
      PowerSeries.C (ratB j (Es (cEnum Es S k i).2).b (bInt Es _)) *
        PowerSeries.expand l hp.out.ne_zero
          (PowerSeries.expand q q0 (argument (cCols j hq Es S hS k) i)) := by
    change (II159.scale l l : PowerSeries (II119.base l j)) *
      PowerSeries.expand (cEnum Es S k i).1.val m0 ((Polynomial.C (ratB j (Es (cEnum Es S k i).2).b
        (bInt Es _)) : Polynomial (II119.base l j)) : PowerSeries (II119.base l j)) *
      (if l = l then PowerSeries.expand l hp.out.ne_zero
        (PowerSeries.expand q q0 (argument (cCols j hq Es S hS k) i)) else _) = _
    rw [sl, ite_eq_left rfl, Polynomial.coe_C, PowerSeries.expand_C, Nat.cast_one, one_mul]
  have e2 : (II159.scale l ((cRow j hq Es S hS k i).branch (Sum.inl 2)) :
        PowerSeries (II119.base l j)) * PowerSeries.expand (cEnum Es S k i).1.val m0
          ((cRow j hq Es S hS k i).pol (Sum.inl 2) : PowerSeries (II119.base l j)) *
        (if (cRow j hq Es S hS k i).branch (Sum.inl 2) = l then
          PowerSeries.expand l hp.out.ne_zero
            (PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 2)))
          else PowerSeries.expand q q0 (cTgt j hq Es S hS k i (Sum.inl 2))) =
      PowerSeries.expand q q0 (PowerSeries.expand (cEnum Es S k i).1.val m0
        (if 0 < (cEnum Es S k i).2.val then Ser j hq Es ((cEnum Es S k i).2.val - 1) else 0)) := by
    change (II159.scale l 1 : PowerSeries (II119.base l j)) *
      PowerSeries.expand (cEnum Es S k i).1.val m0
        ((if 0 < (cEnum Es S k i).2.val then (1 : Polynomial (II119.base l j)) else 0 :
          Polynomial (II119.base l j)) : PowerSeries (II119.base l j)) *
      (if 1 = l then _ else PowerSeries.expand q q0
        (argument (cCols j hq Es S hS k) (cPrev Es S k i))) = _
    rw [s1, ite_eq_right l1, hprev, Nat.cast_one, one_mul]
    split
    · rw [Polynomial.coe_one, map_one, one_mul]
    · rw [Polynomial.coe_zero, map_zero, zero_mul, map_zero]
  rw [e0, e1, e2, cArgument]
  have hb : PowerSeries.expand q q0 (PowerSeries.expand (cEnum Es S k i).1.val m0
      (PowerSeries.expand l hp.out.ne_zero (Ser j hq Es (cEnum Es S k i).2))) =
      PowerSeries.expand l hp.out.ne_zero (PowerSeries.expand q q0
        (PowerSeries.expand (cEnum Es S k i).1.val m0 (Ser j hq Es (cEnum Es S k i).2))) := by
    rw [comm _ l, comm q l]
  have hc := congrArg (PowerSeries.expand (cEnum Es S k i).1.val m0)
    (Ser_chain j hq Es (cEnum Es S k i).2)
  rw [map_add, comm _ q] at hc
  refine hc.trans ?_
  change PowerSeries.expand (cEnum Es S k i).1.val m0
    (if (cEnum Es S k i).2.val = 0 then thB j else 0) + _ = PowerSeries.expand (cEnum Es S k i).1.val m0
    (if (cEnum Es S k i).2.val = 0 then thB j else 0) + _
  congr 1
  simp only [map_add, map_mul, PowerSeries.expand_C, map_natCast, hb]
  ring

variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]

/-- **The truncated Witt equation of the constant columns** (Lemma `norm:wittsub` for
(mixed:chain)). -/
theorem cRow_exec (i : Fin (cCols j hq Es S hS k).count) :
    WittVector.truncate (II153.len (cEnum Es S k i).1)
        (II159.redLift l j C (argument (cCols j hq Es S hS k) i)) =
      WittVector.truncate (II153.len (cEnum Es S k i).1)
        ((cRow j hq Es S hS k i).run (II159.redLift l j C)
          (fun z => PowerSeries.expand q (by omega) (reduced C (cCols j hq Es S hS k) z))) := by
  have q0 : q ≠ 0 := by omega
  have h0 := congrArg (II159.redLift l j C) (cRow_uncut j hq Es S hS k i)
  rw [h0, II159.Row.run, map_add, map_sum, map_add, map_sum, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul (II159.redLift l j C), map_mul (II159.redLift l j C), map_natCast]
  simp only [apply_ite (II159.redLift l j C), II159.redShift]
  let : CharP (PowerSeries C) l := ⟨fun n => by
    rw [← map_natCast (PowerSeries.C : C →+* PowerSeries C),
      map_eq_zero_iff _ PowerSeries.C_injective, CharP.cast_eq_zero_iff C l]⟩
  refine II159.cut _ ((cRow j hq Es S hS k i).branch e) _
    (vec (cCols j hq Es S hS k)
      (fun z => PowerSeries.expand q q0 (reduced C (cCols j hq Es S hS k) z))
      ((cRow j hq Es S hS k i).wire e)) ?_ _
  intro n hn
  have key : ∀ w : Fin (cCols j hq Es S hS k).count, n < II153.len (cEnum Es S k w).1 →
      (II159.redLift l j C (PowerSeries.expand q q0 (argument (cCols j hq Es S hS k) w))).coeff n =
      (vec (cCols j hq Es S hS k)
        (fun z => PowerSeries.expand q q0 (reduced C (cCols j hq Es S hS k) z)) w).coeff n :=
    fun w hw => (II159.redVec C (cCols j hq Es S hS k) q q0 w n hw).symm
  rcases e with e | d
  · have hn' : n < II153.len (cEnum Es S k i).1 := by omega
    fin_cases e
    · exact key i hn'
    · exact key i hn'
    · refine key (cPrev Es S k i) ?_
      have h := congrArg (fun z : CSlot Es S k => II153.len z.1) (cPrev_spec Es S k i)
      exact hn'.trans_eq h.symm
  · have hd := letter_ne Es d.property
    have hn' : n + 1 < II153.len (cEnum Es S k i).1 := by
      have hb : (if (cRow j hq Es S hS k i).branch (Sum.inr d) = 1 ∨
          (cRow j hq Es S hS k i).branch (Sum.inr d) = l then 0 else 1) = 1 :=
        ite_eq_right (not_or.mpr hd)
      rw [hb] at hn
      exact hn
    obtain ⟨h1, h2, h3⟩ := cChild_spec Es S k i (by omega : 1 < II153.len (cEnum Es S k i).1) d.property
    have e1 : cTgt j hq Es S hS k i (Sum.inr d) =
        argument (cCols j hq Es S hS k) (cChild Es S k i d.val) := by
      refine Eq.trans ?_ (cArgument j hq Es S hS k (cChild Es S k i d.val)).symm
      exact expand_congr _ _ h1.symm (by rw [h3])
    rw [e1]
    exact key (cChild Es S k i d.val) (by omega)

/-- The reduced constant series satisfy the equations of the presented rows. -/
theorem cRow_eq (z : Fin (cCols j hq Es S hS k).dim) (D : Polynomial C)
    (P : TestPoly C (cCols j hq Es S hS k).dim)
    (rep : II159.Presents C (cRow j hq Es S hS k ((cCols j hq Es S hS k).index z).1)
      ((cCols j hq Es S hS k).index z).2.val D P) :
    algebraMap (Polynomial C) (PowerSeries C) D * reduced C (cCols j hq Es S hS k) z =
      germ (fun z => PowerSeries.expand q (by omega) (reduced C (cCols j hq Es S hS k) z)) P := by
  let i := ((cCols j hq Es S hS k).index z).1
  let n : Fin (II153.len (cEnum Es S k i).1) := ((cCols j hq Es S hS k).index z).2
  have E := congrArg (fun t : TruncatedWittVector l (II153.len (cEnum Es S k i).1) (PowerSeries C) =>
    t.coeff n) (cRow_exec j hq Es S hS k C i)
  simp only [WittVector.coeff_truncate] at E
  rw [II159.evaluated C _ _ _ _ rep]
  exact congrArg (fun t => algebraMap (Polynomial C) _ D * t) E

end Cols

end CandidateII.Mixed
