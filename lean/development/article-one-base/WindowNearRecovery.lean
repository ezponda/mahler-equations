import WindowNearCarries

/-! Arithmetic recovery for a regular slot after minimal-block isolation. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- The nonzero coefficient at a recovered regular slot determines every
prime valuation of its smooth dilation. The conductor condition acts on
the actual positive Taylor index, so cancellation in that index is excluded. -/
theorem recoverWindowDilation (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad e : S → ℕ) (active : Finset S)
    (u f t s : ℕ) (hu : 0 < u) (hf : 0 < f) (ht : 0 < t) (hsp : 0 < s)
    (present : ∀ p ∈ active, 0 < a p) (coprime : ∀ p ∈ active, ¬ p.val ∣ e p)
    (padding : ∀ p : S, 0 < pad p) (uCoprime : ∀ p : S, ¬ p.val ∣ u)
    (seedNonzero : ∀ p : S, p.val ∣ f → ¬ p.val ∣ t)
    (ext : index S a ∣ f*s)
    (identity : u * index S a = (∑ p ∈ active, e p * nearWindowBox S a p pad) + t*s) :
    ∀ p : S, s.factorization p.val = if p ∈ active then a p-1 else a p := by
  intro p
  let A := ∑ j ∈ active, e j * nearWindowBox S a j pad
  let Q := index S a
  change u*Q = A+t*s at identity
  have prime := hs p p.property
  have hQ : 0 < Q := indexPos hs a
  have valQ : Q.factorization p.val = a p := indexFactor hs a p
  have valUQ : (u*Q).factorization p.val = a p := by
    rw [Nat.factorization_mul hu.ne' hQ.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (uCoprime p),valQ,zero_add]
  have hts : t*s ≠ 0 := Nat.mul_ne_zero ht.ne' hsp.ne'
  have haBound : a p ≤ f.factorization p.val+s.factorization p.val := by
    have bd := (Nat.factorization_le_iff_dvd hQ.ne' (Nat.mul_ne_zero hf.ne' hsp.ne')).mpr ext p.val
    rwa [valQ,Nat.factorization_mul hf.ne' hsp.ne',Finsupp.add_apply] at bd
  have getVal (k : ℕ) (d : p.val^k ∣ t*s) (n : ¬ p.val^(k+1) ∣ t*s) :
      (t*s).factorization p.val = k := by
    rw [prime.pow_dvd_iff_le_factorization hts] at d n
    omega
  have valTS : (t*s).factorization p.val = t.factorization p.val+s.factorization p.val := by
    rw [Nat.factorization_mul ht.ne' hsp.ne',Finsupp.add_apply]
  by_cases mem : p ∈ active
  · rw [if_pos mem]
    have ap := present p mem
    have forbid : ¬ p.val^(a p) ∣ A :=
      nearWindowShiftsDropPrime S hs a pad e active p mem ap (coprime p mem)
    have low : p.val^(a p-1) ∣ A := by
      apply dvd_sum
      intro q hq
      apply dvd_mul_of_dvd_right _ _
      apply (prime.pow_dvd_iff_le_factorization (nearWindowBox_pos S hs a q pad).ne').mpr
      rw [nearWindowBox_factorization S hs a q p pad]
      split <;> omega
    have pQ : p.val^(a p) ∣ u*Q :=
      (prime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hu.ne' hQ.ne')).mpr (by rw [valUQ])
    have kv : (t*s).factorization p.val = a p-1 := by
      apply getVal
      · have d : p.val^(a p-1) ∣ A+t*s := identity ▸ (Nat.pow_dvd_pow _ (by omega)).trans pQ
        exact (Nat.dvd_add_iff_right low).mpr d
      · rw [show a p-1+1 = a p by omega]
        exact fun hd => forbid ((Nat.dvd_add_iff_left hd).mpr (identity ▸ pQ))
    have fp : p.val ∣ f := by
      apply nearWindowActivePrimeDividesConductor S hs a pad e active p mem ap (coprime p mem)
      have fd : Q ∣ f*(t*s) := ext.trans (by
        rw [← mul_assoc,mul_comm f t,mul_assoc]
        exact dvd_mul_left _ _)
      have fq : Q ∣ f*(u*Q) := by
        rw [← mul_assoc]
        exact dvd_mul_left _ _
      rw [identity,mul_add] at fq
      exact (Nat.dvd_add_iff_left fd).mpr fq
    rw [valTS,Nat.factorization_eq_zero_of_not_dvd (seedNonzero p fp),zero_add] at kv
    exact kv
  · rw [if_neg mem]
    have big : p.val^(a p+1) ∣ A := by
      apply dvd_sum
      intro q hq
      apply dvd_mul_of_dvd_right _ _
      apply (prime.pow_dvd_iff_le_factorization (nearWindowBox_pos S hs a q pad).ne').mpr
      have neq : p ≠ q := fun eq => mem (eq.symm ▸ hq)
      rw [nearWindowBox_factorization S hs a q p pad,if_neg neq]
      have := padding p
      omega
    have low := (Nat.pow_dvd_pow p.val (Nat.le_succ (a p))).trans big
    have pQ : p.val^(a p) ∣ u*Q :=
      (prime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hu.ne' hQ.ne')).mpr (by rw [valUQ])
    have noBig : ¬ p.val^(a p+1) ∣ u*Q := by
      rw [prime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hu.ne' hQ.ne'),valUQ]
      omega
    have kv : (t*s).factorization p.val = a p := getVal _
      ((Nat.dvd_add_iff_right low).mpr (identity ▸ pQ))
      (fun h => noBig (identity.symm ▸ dvd_add big h))
    rw [valTS] at kv
    by_cases fp : p.val ∣ f
    · simpa only [Nat.factorization_eq_zero_of_not_dvd (seedNonzero p fp),zero_add] using kv
    · rw [Nat.factorization_eq_zero_of_not_dvd fp,zero_add] at haBound
      omega

/-- The recovered index has precisely the dilation and Taylor degree of
the regular-slot formula. The product removes each active prime once. -/
theorem recoverWindowIndices (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad e : S → ℕ) (active : Finset S)
    (u f t s : ℕ) (hu : 0 < u) (hf : 0 < f) (ht : 0 < t) (hsp : 0 < s)
    (smooth : s.primeFactors ⊆ S)
    (present : ∀ p ∈ active, 0 < a p) (coprime : ∀ p ∈ active, ¬ p.val ∣ e p)
    (padding : ∀ p : S, 0 < pad p) (uCoprime : ∀ p : S, ¬ p.val ∣ u)
    (seedNonzero : ∀ p : S, p.val ∣ f → ¬ p.val ∣ t)
    (ext : index S a ∣ f*s)
    (identity : u * index S a = (∑ p ∈ active, e p * nearWindowBox S a p pad) + t*s) :
    let b := ∏ p ∈ active, p.val
    s = index S a / b ∧
      t = b*u - (b * ∑ p ∈ active, e p * nearWindowBox S a p pad) / index S a := by
  dsimp
  let c : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => if p ∈ active then 1 else 0)
  let b := ∏ p ∈ active, p.val
  let Q := index S a
  let A := ∑ p ∈ active, e p * nearWindowBox S a p pad
  change s = Q / b ∧ t = b*u-(b*A)/Q
  have hb : index S c = b := by
    unfold index b
    change (∏ x ∈ univ, x.val ^ (if x ∈ active then (1:ℕ) else 0)) = _
    calc
      _ = ∏ x ∈ univ, if x ∈ active then x.val else 1 := by
        apply prod_congr rfl
        intro x _
        by_cases hx : x ∈ active <;> simp [hx]
      _ = _ := by
        classical
        rw [← prod_filter]
        congr 1
        ext x
        simp
  have Qp : 0 < Q := indexPos hs a
  have bp : 0 < b := hb ▸ indexPos hs c
  have val := recoverWindowDilation S hs a pad e active u f t s hu hf ht hsp
    present coprime padding uCoprime seedNonzero ext identity
  have fac : (s*b).factorization = Q.factorization := by
    ext q
    rw [Nat.factorization_mul hsp.ne' bp.ne',Finsupp.add_apply]
    by_cases hq : q ∈ S
    · let p : S := ⟨q,hq⟩
      change s.factorization p.val+b.factorization p.val = (index S a).factorization p.val
      rw [← hb,indexFactor hs,indexFactor hs,val]
      change (if p ∈ active then a p-1 else a p) + (if p ∈ active then 1 else 0) = a p
      by_cases mem : p ∈ active
      · simp only [if_pos mem]
        have := present p mem
        omega
      · simp [mem]
    · have outside (m : S →₀ ℕ) : (index S m).factorization q = 0 := by
        unfold index
        rw [Nat.factorization_prod_apply (fun (p : S) _ => pow_ne_zero _ (hs p p.property).ne_zero)]
        simp [Nat.factorization_pow,fun p : S => (hs p p.property).factorization,
          Finsupp.single_eq_of_ne,show ∀ p : S, q ≠ p.val from fun p eq => hq (eq.symm ▸ p.property)]
      have sz : s.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa using (fun he => hq (smooth he) : q ∉ s.primeFactors)
      rw [sz,← hb,outside,outside,zero_add]
  have sb : s*b = Q :=
    Nat.dvd_antisymm ((Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hsp.ne' bp.ne') Qp.ne').mp fac.le)
      ((Nat.factorization_le_iff_dvd Qp.ne' (Nat.mul_ne_zero hsp.ne' bp.ne')).mp fac.ge)
  constructor
  · rw [← sb,Nat.mul_div_cancel _ bp]
  have ident : b*u*Q = b*A+t*Q := by
    rw [mul_assoc,identity,mul_add,← sb]
    ac_rfl
  have qeq := congrArg (fun x : ℕ => x/Q) ident
  rw [Nat.mul_div_cancel _ Qp,Nat.add_mul_div_right _ _ Qp] at qeq
  omega

end ArticleI.Manuscript
