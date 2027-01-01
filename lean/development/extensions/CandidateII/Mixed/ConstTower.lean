import CandidateII.Mixed.TowerSum
import CandidateII.Mixed.Statement
import CandidateII.Mixed.ConstActual

/-!
# The tower of the constant equations

The rows of (mixed:chain) at the points `α^{q^h n}`, `q ∤ n`, form a system of full row rank: the
coordinate `(j, n)` occurs in its own row with the coefficient `a_j ≠ 0`, and the other rows in which it
occurs have a smaller label, or the same label and a larger position in the chain (`const_full`).
The tower has the format of Lemma `core:height` (`const_format`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II108
open scoped Classical

variable {l q : ℕ} [hl : Fact l.Prime] {K : Type} [Field K] [CharZero K] {r : ℕ}
  (Es : Fin r → ConstEq l q)

/-- All letters of the chain, with the letter `1` of the equations and of the previous series. -/
def chainLetters : Finset ℕ := insert 1 (insert l (allLetters Es))

theorem mem_chainLetters (j : ℕ) {d : ℕ} (hd : d ∈ (chainSymbols Es j).support) :
    d ∈ chainLetters Es := by
  unfold chainSymbols at hd
  split_ifs at hd with h
  · rcases (Es ⟨j, h⟩).mem_support hd with rfl | rfl | hd
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hd⟩))
  · simp at hd

theorem symbol_one (E : ConstEq l q) : E.symbol 1 = E.a := by
  unfold ConstEq.symbol
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hl.out.ne_one.symm, Finsupp.finsetSum_apply, Finset.sum_eq_zero, add_zero,
    add_zero]
  intro d hd
  exact Finsupp.single_eq_of_ne (E.letters d hd).1.ne

theorem unit_ne {a : ℚ} (h : a.num.natAbs.Coprime l) : a ≠ 0 := by
  rintro rfl
  have h1 : Nat.gcd 0 l = 1 := h
  rw [Nat.gcd_zero_left] at h1
  exact hl.out.ne_one h1

section Row
variable (K) (T : ℕ → ℕ →₀ ℚ)

omit [CharZero K] in
theorem crd_apply {j k : ℕ} (h : j < r ∧ 0 < k ∧ ¬ q ∣ k) (y : ChainIndex q r) :
    (crd (K := K) q r j k).2 y = if y.val = (j, k) then 1 else 0 := by
  rw [crd, dite_eq_left h]
  change Finsupp.single _ (1 : K) y = _
  by_cases e : y.val = (j, k)
  · rw [ite_eq_left e, show (⟨(j, k), h⟩ : ChainIndex q r) = y from Subtype.ext e.symm,
      Finsupp.single_eq_same]
  · rw [ite_eq_right e, Finsupp.single_eq_of_ne]
    exact fun h1 => e (congrArg Subtype.val h1)

omit [CharZero K] in
theorem crd_fst (j k : ℕ) : (crd (K := K) q r j k).1 = 0 := by
  unfold crd
  split <;> rfl

omit [CharZero K] in
theorem chainSum_fst (j n : ℕ) : (chainSum (K := K) q r T j n).1 = 0 := by
  rw [chainSum, Prod.fst_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Prod.smul_fst, crd_fst, smul_zero]

variable {T}

omit [CharZero K] in
/-- The coefficients of `Σ_d T_j[d] (j, n d)`. -/
theorem chainSum_apply (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) {j n : ℕ} (hj : j < r)
    (hn : 0 < n ∧ ¬ q ∣ n) (y : ChainIndex q r) :
    (chainSum (K := K) q r T j n).2 y =
      if y.val.1 = j ∧ n ∣ y.val.2 then ((T j (y.val.2 / n) : ℚ) : K) else 0 := by
  rw [chainSum, Prod.snd_sum, Finsupp.finsetSum_apply]
  have e : ∀ d ∈ (T j).support, (((T j d : ℚ) : K) • crd q r j (n * d)).2 y =
      if y.val = (j, n * d) then ((T j d : ℚ) : K) else 0 := by
    intro d hd
    rw [Prod.smul_snd, Finsupp.smul_apply, crd_apply K ⟨hj, label_mul hn (hT j d hd)⟩, smul_eq_mul]
    split
    · rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl e]
  split
  · rename_i h
    obtain ⟨h1, d, h2⟩ := h
    have h3 : y.val.2 / n = d := by rw [h2, Nat.mul_div_cancel_left _ hn.1]
    have h4 : ∀ d', y.val = (j, n * d') ↔ d' = d := by
      intro d'
      rw [Prod.ext_iff, h2]
      constructor
      · exact fun h => (Nat.eq_of_mul_eq_mul_left hn.1 h.2).symm
      · rintro rfl
        exact ⟨h1, rfl⟩
    simp only [h4, h3]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h5
      rw [Finsupp.notMem_support_iff.mp h5, Rat.cast_zero]
  · rename_i h
    refine Finset.sum_eq_zero fun d _ => ite_eq_right fun h1 => h ?_
    rw [h1]
    exact ⟨rfl, dvd_mul_right _ _⟩

omit [CharZero K] in
/-- The matrix entries of (mixed:chain). -/
theorem chainStep_apply (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (α : K) (h : ℕ)
    (x y : ChainIndex q r) : (chainStep q T α h x).2 y =
      (if y.val.1 = x.val.1 ∧ x.val.2 ∣ y.val.2 then ((T x.val.1 (y.val.2 / x.val.2) : ℚ) : K) else 0) +
      if x.val.1 = y.val.1 + 1 ∧ y.val.2 = x.val.2 then 1 else 0 := by
  obtain ⟨⟨j, n⟩, hj, hn, hqn⟩ := x
  rcases j with _ | j
  · change ((_, 0) + chainSum q r T 0 n : AffineRow K _).2 y = _
    rw [Prod.snd_add, zero_add, chainSum_apply K hT hj ⟨hn, hqn⟩,
      ite_eq_right (c := 0 = y.val.1 + 1 ∧ _) (fun h => absurd h.1 (by omega)), add_zero]
  · change (chainSum q r T (j + 1) n + crd q r j n : AffineRow K _).2 y = _
    rw [Prod.snd_add, Finsupp.add_apply, chainSum_apply K hT hj ⟨hn, hqn⟩,
      crd_apply K ⟨by omega, hn, hqn⟩]
    congr 1
    by_cases h1 : y.val = (j, n)
    · rw [ite_eq_left h1, ite_eq_left]
      rw [h1]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h1, ite_eq_right]
      rintro ⟨h2, h3⟩
      exact h1 (Prod.ext (by dsimp only at h2; omega) h3)

omit [CharZero K] in
theorem chainStep_fst (α : K) (h : ℕ) (x : ChainIndex q r) : (chainStep q T α h x).1 =
    if x.val.1 = 0 then α ^ (q ^ h * x.val.2) / (1 - α ^ (q ^ h * x.val.2)) else 0 := by
  obtain ⟨⟨j, n⟩, hj, hn, hqn⟩ := x
  rcases j with _ | j
  · change ((_, 0) + chainSum q r T 0 n : AffineRow K _).1 = _
    rw [Prod.fst_add, chainSum_fst, add_zero, ite_eq_left rfl]
  · change (chainSum q r T (j + 1) n + crd q r j n : AffineRow K _).1 = _
    rw [Prod.fst_add, chainSum_fst, crd_fst, add_zero, ite_eq_right (Nat.succ_ne_zero j)]

end Row

variable (hql : Nat.Coprime q l) (α : K) (H : ℕ)

/-- The rows of (mixed:chain) from level `H`. -/
def chainRows : ℕ → ChainIndex q r → AffineRow K (ChainIndex q r) :=
  fun k x => chainStep q (chainSymbols Es) α (H + k) x

include hql in
/-- **Full row rank on the constant block.** -/
theorem const_full : RowRank (chainRows Es α H) := by
  have hT : ∀ j, ∀ d ∈ (chainSymbols Es j).support, 0 < d ∧ Nat.Coprime d q :=
    fun j _ hd => support_chainSymbols hl.out.pos hql Es j hd
  intro k m n Z U cover
  have diag0 : ∀ x : ChainIndex q r, (chainRows Es α H k x).2 x ≠ 0 := by
    intro x
    rw [chainRows, chainStep_apply K hT, ite_eq_left ⟨rfl, dvd_rfl⟩,
      ite_eq_right (fun h => absurd h.1 (by omega)), add_zero, Nat.div_self x.property.2.1]
    have h := chainSymbols_of_lt Es ⟨x.val.1, x.property.1⟩
    rw [show chainSymbols Es x.val.1 = _ from h, symbol_one]
    exact Rat.cast_ne_zero.mpr (unit_ne (Es ⟨x.val.1, x.property.1⟩).unit_a.1)
  choose J key using fun i => cover i (Z i) (diag0 (Z i))
  refine Eq.trans ?_ (Fintype.card_fin m)
  apply LinearIndependent.rank_matrix
  apply independentOfPivot _ (fun i => toLex (-((Z i).val.2 : ℤ), (Z i).val.1)) J
  · intro i
    change (chainRows Es α H k (Z i)).2 (U (J i)) ≠ 0
    rw [key]
    exact diag0 _
  · intro i a ne hn
    change (chainRows Es α H k (Z a)).2 (U (J i)) ≠ 0 at hn
    rw [key, chainRows, chainStep_apply K hT] at hn
    by_cases h1 : (Z i).val.1 = (Z a).val.1 ∧ (Z a).val.2 ∣ (Z i).val.2
    · have h2 : (Z i).val.2 ≠ (Z a).val.2 := fun h2 =>
        ne (Z.injective (Subtype.ext (Prod.ext h1.1 h2))).symm
      have h3 := lt_of_le_of_ne (Nat.le_of_dvd (Z i).property.2.1 h1.2) h2.symm
      apply Prod.Lex.left
      change -((Z i).val.2 : ℤ) < -((Z a).val.2 : ℤ)
      omega
    · rw [ite_eq_right h1, zero_add] at hn
      have h2 : (Z a).val.1 = (Z i).val.1 + 1 ∧ (Z i).val.2 = (Z a).val.2 := by
        by_contra h
        exact hn (ite_eq_right h)
      rw [h2.2]
      apply Prod.Lex.right
      change (Z i).val.1 < (Z a).val.1
      omega

/-- The tower of the constant equations over a finite set of coordinates. -/
def constTower (s : Finset (ChainIndex q r)) : Tower K (ChainIndex q r) :=
  rowTower (chainRows Es α H) (const_full Es hql α H) s

variable (s : Finset (ChainIndex q r))

/-- The largest starting label. -/
def constBase : ℕ := s.sup (fun x => x.val.2) + 1

/-- The growth of the labels at one step. -/
def constGrow : ℕ := (chainLetters Es).sup id + 1

omit [CharZero K] in
include hql in
theorem const_reach (k : ℕ) (u : ChainIndex q r) (hu : u ∈ rowLevels (chainRows Es α H) s k) :
    ∃ z ∈ s, u.val.2 ∈ labelBox (fun d : chainLetters Es => d.val) z.val.2 k ∧
      u.val.2 ≤ constBase s * constGrow Es ^ k := by
  have hT : ∀ j, ∀ d ∈ (chainSymbols Es j).support, 0 < d ∧ Nat.Coprime d q :=
    fun j _ hd => support_chainSymbols hl.out.pos hql Es j hd
  induction k generalizing u with
  | zero =>
    refine ⟨u, hu, ?_, ?_⟩
    · have h := labelBox_mem (fun d : chainLetters Es => d.val) u.val.2 0 (fun _ => 0) (fun _ => le_rfl)
      simpa only [pow_zero, Finset.prod_const_one, mul_one] using h
    · rw [pow_zero, mul_one]
      exact le_trans (Finset.le_sup (f := fun x : ChainIndex q r => x.val.2) hu) (Nat.le_succ _)
  | succ k ih =>
    obtain ⟨v, hv, hn⟩ := (mem_rowLevels_succ _ _ _ _).mp hu
    obtain ⟨z, hz, hm, hb⟩ := ih v hv
    rw [chainRows, chainStep_apply K hT] at hn
    have hd : ∃ d ∈ chainLetters Es, u.val.2 = v.val.2 * d := by
      by_cases h1 : u.val.1 = v.val.1 ∧ v.val.2 ∣ u.val.2
      · obtain ⟨h1, d, h2⟩ := h1
        by_cases h3 : d ∈ (chainSymbols Es v.val.1).support
        · exact ⟨d, mem_chainLetters Es _ h3, h2⟩
        · refine absurd ?_ hn
          rw [ite_eq_left ⟨h1, d, h2⟩, h2, Nat.mul_div_cancel_left _ v.property.2.1,
            Finsupp.notMem_support_iff.mp h3, Rat.cast_zero, zero_add]
          exact ite_eq_right fun h => absurd h.1 (by omega)
      · rw [ite_eq_right h1, zero_add] at hn
        have h2 : v.val.1 = u.val.1 + 1 ∧ u.val.2 = v.val.2 := by
          by_contra h
          exact hn (ite_eq_right h)
        exact ⟨1, Finset.mem_insert_self _ _, by rw [mul_one]; exact h2.2⟩
    obtain ⟨d, hd, he⟩ := hd
    refine ⟨z, hz, ?_, ?_⟩
    · rw [he]
      exact boxNext _ hm hd
    · rw [he, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hb (le_trans (Finset.le_sup (f := id) hd) (Nat.le_succ _))

omit [CharZero K] in
include hql in
theorem const_card (k : ℕ) : (rowLevels (chainRows Es α H) s k).card ≤
    (r * s.card) * (k + 1) ^ (chainLetters Es).card := by
  let box := s.biUnion fun z => labelBox (fun d : chainLetters Es => d.val) z.val.2 k
  have sub : (rowLevels (chainRows Es α H) s k).image Subtype.val ⊆ Finset.range r ×ˢ box := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, hm, _⟩ := const_reach Es hql α H s k u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr u.property.1,
      Finset.mem_biUnion.mpr ⟨z, hz, hm⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product, Finset.card_range, mul_assoc]
  refine Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => (k + 1) ^ (chainLetters Es).card) fun z _ => ?_).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul])
  simpa using labelBox_card (fun d : chainLetters Es => d.val) z.val.2 k

/-- The finitely many entries of the constant matrices. -/
def constEntries (K : Type) [Field K] {l q r : ℕ} (Es : Fin r → ConstEq l q) : Finset (Polynomial K) :=
  insert 0 (insert 1 ((Finset.range r ×ˢ chainLetters Es).image fun x =>
    Polynomial.C ((chainSymbols Es x.1 x.2 : ℚ) : K)))

omit [CharZero K] in
theorem const_entry (hT : ∀ j, ∀ d ∈ (chainSymbols Es j).support, 0 < d ∧ Nat.Coprime d q) (h : ℕ)
    (x y : ChainIndex q r) (z : K) :
    fits (constEntries K Es) z ((chainStep q (chainSymbols Es) α h x).2 y) := by
  rw [chainStep_apply K hT]
  by_cases h1 : y.val.1 = x.val.1 ∧ x.val.2 ∣ y.val.2
  · rw [ite_eq_left h1, ite_eq_right (fun h => absurd h.1 (by omega)), add_zero]
    by_cases h3 : y.val.2 / x.val.2 ∈ (chainSymbols Es x.val.1).support
    · refine ⟨Polynomial.C _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(x.val.1, y.val.2 / x.val.2), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr x.property.1, mem_chainLetters Es _ h3⟩, rfl⟩)), ?_⟩
      rw [Polynomial.eval_C]
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      rw [Finsupp.notMem_support_iff.mp h3, Rat.cast_zero, Polynomial.eval_zero]
  · rw [ite_eq_right h1, zero_add]
    split
    · exact ⟨1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Polynomial.eval_one.symm⟩
    · exact ⟨0, Finset.mem_insert_self _ _, Polynomial.eval_zero.symm⟩

/-- **The constant tower has the format of Lemma `core:height`.** -/
theorem const_format {Ω : Type} [NormedField Ω] [Algebra K Ω] (hq : 2 ≤ q)
    (hz : ‖algebraMap K Ω α‖ < 1) : format (constTower Es hql α H s) (α ^ q ^ H) := by
  have hT : ∀ j, ∀ d ∈ (chainSymbols Es j).support, 0 < d ∧ Nat.Coprime d q :=
    fun j _ hd => support_chainSymbols hl.out.pos hql Es j hd
  refine ⟨constEntries K Es, {(Polynomial.X, 1 - Polynomial.X), (0, 1)}, r * s.card,
    (chainLetters Es).card, constBase s, q * constGrow Es,
    hq.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)), fun k => ⟨const_card Es hql α H s k, ?_⟩⟩
  intro i
  let u := enum (rowLevels (chainRows Es α H) s k) i
  obtain ⟨_, _, _, hb⟩ := const_reach Es hql α H s k u (enum_mem _ i)
  have pos : 0 < u.val.2 := u.property.2.1
  have power : (α ^ q ^ H) ^ (q ^ k * u.val.2) = α ^ (q ^ (H + k) * u.val.2) := by
    rw [pow_add, ← pow_mul, mul_assoc]
  refine ⟨q ^ k * u.val.2, by positivity, ?_, ?_, fun j => ?_⟩
  · rw [mul_pow, mul_left_comm]
    exact Nat.mul_le_mul_left _ hb
  · rw [power]
    change ∃ p ∈ _, _ ∧ (chainStep q (chainSymbols Es) α (H + k) u).1 = _
    rw [chainStep_fst]
    split
    · refine ⟨_, Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        intro h
        have h1 : α ^ (q ^ (H + k) * u.val.2) = 1 := (sub_eq_zero.mp h).symm
        have h2 : ‖algebraMap K Ω α‖ ^ (q ^ (H + k) * u.val.2) < 1 :=
          pow_lt_one₀ (norm_nonneg _) hz (by positivity)
        rw [← norm_pow, ← map_pow, h1, map_one, norm_one] at h2
        exact lt_irrefl _ h2
      · rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩
      · rw [Polynomial.eval_one]
        exact one_ne_zero
      · rw [Polynomial.eval_zero, zero_div]
  · exact const_entry Es α hT _ _ _ _

/-- **One step of the constant tower** (mixed:chain). -/
theorem const_step {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] (hq : 2 ≤ q)
    (hz : ‖algebraMap K Ω α‖ < 1) :
    (constTower Es hql α H s).Step (fun k => chainValue Ω q (chainSymbols Es) α k) H :=
  rowTower_step _ _ _ _ _ fun k x => chainStep_value hq (chainSymbols Es)
    (fun j _ hd => support_chainSymbols hl.out.pos hql Es j hd) hz (H + k) x

end CandidateII.Mixed
