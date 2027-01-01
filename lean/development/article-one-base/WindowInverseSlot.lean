import WindowIsolation

/-! Reconstruction of a local regular choice and uniqueness of its
slot before any summation over labelled occurrences. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

/-- Synthesize the exact local Taylor degree from the data in the
signed row. Positivity needs the total shift to be below the target;
it is checked before performing the natural subtraction. -/
theorem inverseWindowSlot (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad e : S → ℕ) (T : Finset S) (f u : ℕ) (fp : 0 < f)
    (present : ∀ p ∈ T, 0 < a p ∧ p.val ∣ f)
    (room : ∑ p ∈ T, e p * nearWindowBox S a p pad < u*index S a) :
    let Q := index S a
    let b := ∏ p ∈ T, p.val
    let A := ∑ p ∈ T, e p * nearWindowBox S a p pad
    let s := Q/b
    let t := b*u-(b*A)/Q
    0 < s ∧ 0 < t ∧ s.primeFactors ⊆ S ∧ s*b = Q ∧ Q ∣ f*s ∧ u*Q = A+t*s := by
  dsimp only
  let c : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => if p ∈ T then 1 else 0)
  let Q := index S a
  let s := index S (a-c)
  let b := ∏ p ∈ T, p.val
  let A := ∑ p ∈ T, e p * nearWindowBox S a p pad
  change 0 < Q/b ∧ 0 < b*u-(b*A)/Q ∧ (Q/b).primeFactors ⊆ S ∧
    (Q/b)*b = Q ∧ (Q ∣ f*(Q/b)) ∧ u*Q = A+(b*u-(b*A)/Q)*(Q/b)
  have read (p : S) : c p = if p ∈ T then 1 else 0 := rfl
  have hb : index S c = b := by
    unfold index
    simp only [read]
    calc
      _ = ∏ p : S, if p ∈ T then p.val else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hp : p ∈ T <;> simp [hp]
      _ = _ := by
        rw [← prod_filter]
        congr 1
        ext p
        simp
  have sub : ∀ p : S, c p ≤ a p := by
    intro p
    rw [read]
    split
    · exact (present p ‹_›).1
    · exact Nat.zero_le _
  have splitIndex : a-c+c = a := by
    ext p
    rw [Finsupp.add_apply,Finsupp.tsub_apply,Nat.sub_add_cancel (sub p)]
  have Qp : 0 < Q := indexPos hs _
  have bp : 0 < b := hb ▸ indexPos hs _
  have sp : 0 < s := indexPos hs _
  have prodEq : s*b = Q := by
    rw [← hb,← indexAdd,splitIndex]
  have quot : Q/b = s := by rw [← prodEq,Nat.mul_div_cancel _ bp]
  have divf : b ∣ f := by
    rw [← hb]
    apply (Nat.factorization_le_iff_dvd (indexPos hs c).ne' fp.ne').mp
    intro n
    by_cases hn : n ∈ S
    · let p : S := ⟨n,hn⟩
      change (index S c).factorization p.val ≤ f.factorization p.val
      rw [indexFactor hs,read]
      split
      · exact (hs p p.property).factorization_pos_of_dvd fp.ne' (present p ‹_›).2
      · exact Nat.zero_le _
    · have hnot : n ∉ (index S c).primeFactors :=
        fun hp => hn (smoothIndexPrimeFactors S hs c hp)
      rw [← Nat.support_factorization] at hnot
      rw [Finsupp.notMem_support_iff.mp hnot]
      exact Nat.zero_le _
  have divNear (p : S) (hp : p ∈ T) : s ∣ nearWindowBox S a p pad := by
    unfold s nearWindowBox index
    apply Finset.prod_dvd_prod_of_dvd
    intro q _
    apply pow_dvd_pow
    change a q-c q ≤ if q = p then a q-1 else a q+pad q
    by_cases eq : q = p
    · subst q
      simp [read,hp]
    · simp [eq]
      omega
  have divA : s ∣ A :=
    dvd_sum (fun p hp => (divNear p hp).trans (dvd_mul_left _ _))
  obtain ⟨v,hv⟩ := divA
  have room' : v < b*u := by
    have H : A < u*Q := room
    rw [hv,← prodEq,show u*(s*b) = s*(b*u) by ac_rfl] at H
    exact Nat.lt_of_mul_lt_mul_left H
  have correction : (b*A)/Q = v := by
    rw [hv,← prodEq,show b*(s*v) = v*(s*b) by ac_rfl,Nat.mul_div_cancel _ (Nat.mul_pos sp bp)]
  rw [quot,correction]
  refine ⟨sp,Nat.sub_pos_of_lt room',smoothIndexPrimeFactors S hs _,prodEq,?_,?_⟩
  · rw [← prodEq,mul_comm f s]
    exact Nat.mul_dvd_mul_left s divf
  · rw [hv,← prodEq,show u*(s*b) = s*(b*u) by ac_rfl,mul_comm (b*u-v) s,← mul_add,
      Nat.add_sub_of_le room'.le]

/-- At the common scale a smooth dilation with bounded quotient
determines its slot. This does not refer to a particular partition
into minimal blocks. -/
theorem windowSlotUnique (S : Alphabet) (hs : PrimeSet S) (η : ℝ) (ηp : 0 < η) (B : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type} (a : I → S →₀ ℕ) (i j : I) (s bi bj : ℕ),
      (∀ i j, i ≠ j →
        η ≤ ‖(fun v : S => (a i v : ℝ)/Real.log L) - (fun v : S => (a j v : ℝ)/Real.log L)‖) →
      0 < bi → 0 < bj → bi ≤ B → bj ≤ B →
      index S (a i) = bi*s → index S (a j) = bj*s → i = j := by
  let r := η*Real.log 2/2
  have rp : 0 < r := by dsimp [r]; positivity
  have gap : (0:ℝ)+r < η*Real.log 2 := by dsimp [r] at rp ⊢; linarith
  have room := (tendsto_rpow_atTop rp).eventually_gt_atTop (B:ℝ)
  filter_upwards [windowScaledTargetHeight S hs η 0 r 1 ηp gap,room] with L sep big
  intro I a i j s bi bj separated bip bjp biB bjB hi hj
  by_contra ne
  have far := sep (a i) (a j) 1 1 Nat.one_pos Nat.one_pos (by simp) (separated i j ne)
  have pos : 0 < s := by
    by_contra! h
    have s0 : s = 0 := by omega
    exact (indexPos hs (a i)).ne' (by simp [hi,s0])
  rw [one_mul,one_mul,hi,hj] at far
  push_cast at far
  rw [mul_comm (bi:ℤ),mul_comm (bj:ℤ),bandRatioHeightScale _ _ s pos] at far
  have small : (bandRatioHeight (bi:ℤ) (bj:ℤ) : ℝ) ≤ B := by
    exact_mod_cast (bandRatioHeightLe _ _).trans (by simpa using max_le biB bjB)
  exact (far.trans_le small).not_gt big

end ArticleI.Manuscript
