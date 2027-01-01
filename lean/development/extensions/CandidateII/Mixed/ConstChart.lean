import CandidateII.Mixed.ConstInt
import CandidateII.Mixed.Statement

/-!
# The chart of a finite window of constant labels

`const_chart`: finitely many distinct series `W_{[i+1]}(x^N)`, `q ∤ N`, `N ≤ M`, have a chart whose
finite system has size `limit l 1 H M` (`H` the largest extra letter), hence `log Δ = O(log M + n)`,
and whose dimension is at most `r · #labels · (log_ℓ M + 1)^{|I|+1}`. This is the constant part of the
size bound of Lemma `norm:size` as used in the proof of Lemma `mixed:transport`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II150 II151 II156
open scoped Classical

section Cols
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L) (hq : 2 ≤ q) {r : ℕ} (Es : Fin r → ConstEq l q)

/-- The series `W_{[i+1]}(x^N)` over `K` at the coordinate `(i, N)`. -/
def cSer (K : Type) [Field K] {l q r : ℕ} (Es : Fin r → ConstEq l q) (x : ChainIndex q r) :
    PowerSeries K :=
  PowerSeries.expand x.val.2 x.property.2.1.ne' (toSeries (U q (chainSymbols Es) x.val.1))

/-- The largest extra letter. -/
def maxLetter : ℕ := (allLetters Es).sup id

theorem valid_one {a : ℕ} : II106.valid l 1 a ↔ a ≠ 0 ∧ ¬ l ∣ a := by
  unfold II106.valid
  rw [one_mul, Nat.pos_iff_ne_zero, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

/-- Start sites of a finite set of labels. -/
theorem const_seeds {m M : ℕ} (e : Fin m → ChainIndex q r) (hM : ∀ i, (e i).val.2 ≤ M) :
    ∃ S : Finset ℕ, S.card ≤ (Finset.univ.image fun i => (e i).val.2).card ∧
      (∀ a ∈ S, SiteOk l q a) ∧ (∀ a ∈ S, a ≤ M) ∧
      ∀ i, ∃ a ∈ S, ∃ h ≤ Nat.log l M, (e i).val.2 = a * l ^ h := by
  obtain ⟨S, hc, ok, cov⟩ := II153.seeds (l := l) (q := 1) (Finset.univ.image fun i => (e i).val.2) M
    (by
      intro n hn
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨(e i).property.2.1, Nat.coprime_one_right _, hM i⟩)
  refine ⟨S.filter fun a => ¬ q ∣ a, (Finset.card_filter_le _ _).trans hc, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    have h3 := valid_one.mp (ok a h1).1
    exact ⟨h3.1, h2, h3.2⟩
  · intro a ha
    exact (ok a (Finset.mem_filter.mp ha).1).2
  · intro i
    obtain ⟨a, ha, h, hh, he⟩ := cov _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, fun H => (e i).property.2.2 ?_⟩, h, hh, he⟩
    rw [he]
    exact H.mul_right _

variable (S : Finset ℕ) (hS : ∀ a ∈ S, SiteOk l q a) (k : ℕ)

omit hp in
theorem letters_valid [Fact l.Prime] : ∀ d ∈ allLetters Es, II106.valid l 1 d := by
  intro d hd
  have h := letter_ok Es hd
  refine ⟨Nat.pos_of_ne_zero h.1, ?_⟩
  rw [one_mul]
  exact h.2.2

include hS in
theorem starts_valid {M : ℕ} (hM : ∀ a ∈ S, a ≤ M) : ∀ a ∈ S, II106.valid l 1 a ∧ a ≤ M :=
  fun a ha => ⟨valid_one.mpr ⟨(hS a ha).1, (hS a ha).2.2⟩, hM a ha⟩

include hS in
theorem cCols_dim {M : ℕ} (hM : ∀ a ∈ S, a ≤ M) :
    (cCols j hq Es S hS k).dim ≤ r * S.card * (k + 1) ^ ((allLetters Es).card + 1) := by
  change Fintype.card (Σ i, Fin (II153.len (cEnum Es S k i).1)) ≤ _
  have h1 := II153.countSites (l := l) (q := 1) S (allLetters Es) k M (starts_valid S hS hM)
    (letters_valid Es)
  have h2 : Fintype.card (CSlot Es S k) ≤ S.card * (k + 1) ^ (allLetters Es).card * r := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ h1
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (Fintype.card (CSlot Es S k)), (k + 1) :=
      Finset.sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact Nat.sub_le _ _
    _ = Fintype.card (CSlot Es S k) * (k + 1) := by simp
    _ ≤ S.card * (k + 1) ^ (allLetters Es).card * r * (k + 1) := Nat.mul_le_mul_right _ h2
    _ = _ := by rw [pow_succ]; ring

include hS in
theorem cCap {M b : ℕ} (hM : ∀ a ∈ S, a ≤ M)
    (hb : limit l 1 (maxLetter Es) M ≤ b) (i : Fin (Fintype.card (CSlot Es S (Nat.log l M)))) :
    cap l 1 (cEnum Es S (Nat.log l M) i).1.val (II153.len (cEnum Es S (Nat.log l M) i).1) ≤ b := by
  refine le_trans ?_ hb
  have h1 := (II153.reach (l := l) (q := 1) S (allLetters Es) _ _
    (cEnum Es S (Nat.log l M) i).1.property M (starts_valid S hS hM) (letters_valid Es)).2.1
  have h2 : II153.len (cEnum Es S (Nat.log l M) i).1 ≤ Nat.log l M + 1 := Nat.sub_le _ _
  have hl := hp.out.pos
  unfold limit cap maxLetter
  gcongr

/-- The position of the label `N = a ℓ^h` in the columns. -/
theorem const_pos {a h c : ℕ} (ha : a ∈ S) (hh : h ≤ k) (hc : c < r) :
    ∃ p : Fin (cCols j hq Es S hS k).dim,
      (cEnum Es S k ((cCols j hq Es S hS k).index p).1).1.val = a ∧
      ((cCols j hq Es S hS k).index p).2.val = h ∧
      (cEnum Es S k ((cCols j hq Es S hS k).index p).1).2.val = c := by
  obtain ⟨b, hb, hlen⟩ := II153.start a ha (allLetters Es) k
  let i := (cEnum Es S k).symm (b, ⟨c, hc⟩)
  have hi : cEnum Es S k i = (b, ⟨c, hc⟩) := Equiv.apply_symm_apply _ _
  have hlt : h < II153.len (cEnum Es S k i).1 := by
    rw [hi]
    change h < II153.len b
    omega
  refine ⟨(cCols j hq Es S hS k).index.symm ⟨i, ⟨h, hlt⟩⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  refine ⟨?_, rfl, ?_⟩
  · have h1 := congrArg (fun z : CSlot Es S k => z.1.val) hi
    exact h1.trans hb
  · have h1 := congrArg (fun z : CSlot Es S k => z.2.val) hi
    exact h1

variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]

/-- The key of a coordinate of the constant columns. -/
def cKey (p : Fin (cCols j hq Es S hS k).dim) : CKey (CSite l q) r :=
  ((⟨(cEnum Es S k ((cCols j hq Es S hS k).index p).1).1.val, cSite_ok Es S hS k _⟩,
    (cEnum Es S k ((cCols j hq Es S hS k).index p).1).2), ((cCols j hq Es S hS k).index p).2.val)

theorem cKey_injective : Function.Injective (cKey j hq Es S hS k) := by
  intro p p' h
  apply (cCols j hq Es S hS k).index.injective
  have h1 : (cEnum Es S k ((cCols j hq Es S hS k).index p).1) =
      (cEnum Es S k ((cCols j hq Es S hS k).index p').1) :=
    Prod.ext (Subtype.ext (congrArg (fun x : CKey (CSite l q) r => x.1.1.val) h))
      (congrArg (fun x : CKey (CSite l q) r => x.1.2) h)
  have h2 := (cEnum Es S k).injective h1
  have h3 : ((cCols j hq Es S hS k).index p).2.val = ((cCols j hq Es S hS k).index p').2.val :=
    congrArg (fun x : CKey (CSite l q) r => x.2) h
  generalize (cCols j hq Es S hS k).index p = A at h2 h3
  generalize (cCols j hq Es S hS k).index p' = B at h2 h3
  obtain ⟨A1, A2⟩ := A
  obtain ⟨B1, B2⟩ := B
  dsimp only at h2 h3
  subst h2
  rw [Fin.ext h3]

theorem cKey_series (p : Fin (cCols j hq Es S hS k).dim) :
    lifted (cCols j hq Es S hS k) p =
      (serLift j (PowerSeries.expand (cKey j hq Es S hS k p).1.1.val (cKey j hq Es S hS k p).1.1.2.1
        (Ser j hq Es (cKey j hq Es S hS k p).1.2))).coeff (cKey j hq Es S hS k p).2 := by
  have h := congrArg (fun F => (serLift j F).coeff ((cCols j hq Es S hS k).index p).2.val)
    (cArgument j hq Es S hS k ((cCols j hq Es S hS k).index p).1)
  exact h

/-- **The chart of a constant window.** -/
theorem const_chart {m M b : ℕ} (e : Fin m ↪ ChainIndex q r) (hM : ∀ i, (e i).val.2 ≤ M)
    (hb : limit l 1 (maxLetter Es) M ≤ b) :
    ∃ (c : Chart l j C q (by omega) (fun i => cSer K Es (e i)) (l ^ Nat.log l M) b)
      (key : Fin c.n → CKey (CSite l q) r), Function.Injective key ∧
      (∀ p, c.y p = (serLift j (PowerSeries.expand (key p).1.1.val (key p).1.1.2.1
        (Ser j hq Es (key p).1.2))).coeff (key p).2) ∧
      c.n ≤ r * (Finset.univ.image fun i => (e i).val.2).card *
        (Nat.log l M + 1) ^ ((allLetters Es).card + 1) := by
  obtain ⟨S, hcard, hS, hle, cov⟩ := const_seeds (l := l) e hM
  let k := Nat.log l M
  let s := cCols j hq Es S hS k
  have pos : ∀ i, ∃ p : Fin s.dim, (cEnum Es S k (s.index p).1).1.val * l ^ (s.index p).2.val =
      (e i).val.2 ∧ (cEnum Es S k (s.index p).1).2.val = (e i).val.1 := by
    intro i
    obtain ⟨a, ha, h, hh, he⟩ := cov i
    obtain ⟨p, h1, h2, h3⟩ := const_pos j hq Es S hS k ha hh (e i).property.1
    refine ⟨p, ?_, h3⟩
    rw [he]
    exact congrArg₂ (fun x y => x * l ^ y) h1 h2
  choose pos hp1 hp2 using pos
  have pinj : Function.Injective pos := by
    intro i i' h
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((hp2 i).symm.trans ((congrArg (fun p => (cEnum Es S k (s.index p).1).2.val) h).trans
      (hp2 i'))) ((hp1 i).symm.trans ((congrArg (fun p => (cEnum Es S k (s.index p).1).1.val *
        l ^ (s.index p).2.val) h).trans (hp1 i')))
  let A : Matrix (Fin m) (Fin s.dim) K := Matrix.of fun i p => if p = pos i then 1 else 0
  have onto : Function.Surjective A.mulVec := by
    intro z
    refine ⟨Function.extend pos z 0, ?_⟩
    funext i
    change ∑ p, (if p = pos i then (1 : K) else 0) * Function.extend pos z 0 p = z i
    rw [Finset.sum_eq_single (pos i)]
    · rw [ite_eq_left rfl, one_mul, pinj.extend_apply]
    · intro p _ hp
      rw [ite_eq_right hp, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have evaluation : ∀ i, cSer K Es (e i) = ∑ p, PowerSeries.C (A i p) *
      PowerSeries.expand (l ^ (s.index p).2.val) (pow_ne_zero _ hp.out.ne_zero)
        (PowerSeries.map (II119.base l j).subtype (argument s (s.index p).1)) := by
    intro i
    rw [Finset.sum_eq_single (pos i)]
    · have hA : A i (pos i) = 1 := ite_eq_left rfl
      rw [hA, map_one, one_mul]
      have h1 : argument s (s.index (pos i)).1 = _ := cArgument j hq Es S hS k (s.index (pos i)).1
      rw [h1, PowerSeries.map_expand, ← PowerSeries.expand_mul]
      refine expand_congr _ _ ((hp1 i).symm.trans (mul_comm _ _)) ?_
      rw [← hp2 i]
      exact (intSer_map j _ _).symm
    · intro p _ hp
      have hA : A i p = 0 := ite_eq_right hp
      rw [hA, map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  choose D P h0 hd hP rep using fun z => II159.clear C _ (cRow_fits j hq Es S hS k (s.index z).1)
    _ (s.index z).2.isLt
  let r0 : LocalRows C s.dim := ⟨D, P, fun i => (h0 i).trans_ne one_ne_zero⟩
  refine ⟨colChart (by omega) s _ A onto evaluation k (fun _ => Nat.sub_le _ _) r0 b
    (fun i => ⟨(hd i).trans (cCap Es S hS hle hb _), (hP i).trans (cCap Es S hS hle hb _)⟩)
    (fun z => cRow_eq j hq Es S hS k C z (D z) (P z) (rep z))
    (cRow_int j hq Es S hS k C r0 rep), cKey j hq Es S hS k, cKey_injective j hq Es S hS k,
    cKey_series j hq Es S hS k, ?_⟩
  refine (cCols_dim j hq Es S hS k hle).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)

end Cols

end CandidateII.Mixed
