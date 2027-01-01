import WindowCover
import BandStatements

/-! The near boxes from actual smooth target exponents. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- The box at a prime removes one copy of that prime and pads every
other coordinate. -/
noncomputable def nearWindowBox (S : Alphabet) (a : S →₀ ℕ) (p : S) (pad : S → ℕ) : ℕ :=
  index S (Finsupp.equivFunOnFinite.symm (fun q => if q = p then a q-1 else a q+pad q))

theorem nearWindowBox_pos (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ) (p : S) (pad : S → ℕ) :
    0 < nearWindowBox S a p pad := indexPos hs _

theorem nearWindowBox_factorization (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (p q : S) (pad : S → ℕ) : (nearWindowBox S a p pad).factorization q.val =
      if q = p then a q-1 else a q+pad q := by
  unfold nearWindowBox
  rw [indexFactor hs]
  rfl

/-- The actual box sizes leave the precise divisor formula used to
estimate their growth. The formula requires the removed prime to occur. -/
theorem nearWindowBox_size (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (p : S) (pad : S → ℕ) (present : 0 < a p) :
    nearWindowBox S a p pad = (index S a/p.val) * ∏ q ∈ univ.erase p, q.val ^ pad q := by
  let b := Finsupp.equivFunOnFinite.symm (fun q : S => if q = p then 0 else pad q)
  let c := Finsupp.equivFunOnFinite.symm (fun q : S => if q = p then a q-1 else a q)
  have reshape : Finsupp.equivFunOnFinite.symm
      (fun q : S => if q = p then a q-1 else a q+pad q) = c+b := by
    ext q
    by_cases h : q = p <;> simp [h,b,c,Finsupp.add_apply]
  have restore : c+Finsupp.single p 1 = a := by
    ext q
    by_cases h : q = p
    · subst q
      simpa [c,Finsupp.add_apply] using (Nat.sub_add_cancel (Nat.succ_le_of_lt present))
    · simp [c,h,Finsupp.add_apply,Finsupp.single_eq_of_ne h]
  have read : index S (Finsupp.single p 1) = p.val := by
    unfold index
    rw [prod_eq_single p]
    · simp
    · intro q _ h
      rw [Finsupp.single_eq_of_ne h,pow_zero]
    · simp
  rw [nearWindowBox,reshape,indexAdd]
  have whole : index S a = index S c*p.val := by
    rw [← restore,indexAdd,read]
  rw [whole,Nat.mul_div_cancel _ (hs p p.property).pos]
  congr 1
  unfold index
  rw [← prod_erase_mul (univ : Finset S) (fun q => q.val ^ b q) (mem_univ p)]
  have bz : b p = 0 := by simp [b]
  rw [bz,pow_zero,mul_one]
  apply prod_congr rfl
  intro q hq
  simp [b,(mem_erase.mp hq).1]

/-- For a smooth dilation not divisible by the target, a small reduced
quotient supplies a covering near box at a missing target prime. -/
theorem nearWindowBox_covers (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad : S → ℕ) (r H : ℕ) (positive : 0 < r) (smooth : r.primeFactors ⊆ S)
    (padded : ∀ q : S, H < q.val^(pad q+1)) (small : r / r.gcd (index S a) ≤ H)
    (absent : ¬ index S a ∣ r) :
    ∃ p : S, 0 < a p ∧ r ∣ nearWindowBox S a p pad := by
  have exp : ∃ p : S, r.factorization p.val < a p := by
    by_contra no
    push Not at no
    apply absent
    apply (Nat.factorization_le_iff_dvd (indexPos hs a).ne' positive.ne').mp
    intro q
    by_cases hq : q ∈ S
    · change (index S a).factorization (⟨q,hq⟩ : S).val ≤ _
      rw [indexFactor hs]
      exact no ⟨q,hq⟩
    · have zero : (index S a).factorization q = 0 := by
        unfold index
        rw [Nat.factorization_prod_apply (fun (p : S) _ => pow_ne_zero _ (hs p p.property).ne_zero)]
        simp [Nat.factorization_pow,fun p : S => (hs p p.property).factorization,
          Finsupp.single_eq_of_ne,show ∀ p : S, q ≠ p.val from fun p eq => hq (eq.symm ▸ p.property)]
      rw [zero]
      exact Nat.zero_le _
  obtain ⟨p,hp⟩ := exp
  refine ⟨p,(Nat.zero_le _).trans_lt hp,?_⟩
  let pad' (q : ℕ) := if h : q ∈ S then pad ⟨q,h⟩ else 0
  apply nearBoxCovers S (index S a) r p.val (nearWindowBox S a p pad) H
    (indexPos hs a).ne' positive.ne' (nearWindowBox_pos S hs a p pad).ne' smooth _ pad' _ _ _ small
  · rwa [indexFactor hs]
  · rw [nearWindowBox_factorization S hs a p p pad,indexFactor hs,if_pos rfl]
  · intro q hq nq
    change (nearWindowBox S a p pad).factorization (⟨q,hq⟩ : S).val =
      (index S a).factorization (⟨q,hq⟩ : S).val+pad' q
    rw [nearWindowBox_factorization S hs a p ⟨q,hq⟩ pad,indexFactor hs]
    simp [pad',hq,show (⟨q,hq⟩ : S) ≠ p from fun x => nq (congrArg Subtype.val x)]
  · intro q hq
    simpa [pad',hq] using padded ⟨q,hq⟩

end ArticleI.Manuscript
