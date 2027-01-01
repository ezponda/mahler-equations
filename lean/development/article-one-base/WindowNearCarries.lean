import WindowNearBoxes
import FilterCarries

/-! Unique minima for the near shifts of a single target. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- An active near position for `p` creates a unique missing power at
`p`. Other active positions contribute only multiples of the full
power; no cancellation or collision can restore the missing power. -/
theorem nearWindowShiftsDropPrime (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad e : S → ℕ) (active : Finset S) (p : S) (hp : p ∈ active)
    (present : 0 < a p) (coprime : ¬ p.val ∣ e p) :
    ¬ p.val^(a p) ∣ ∑ q ∈ active, e q * nearWindowBox S a q pad := by
  have prime := hs p p.property
  let shift (q : S) := e q * nearWindowBox S a q pad
  have epos : e p ≠ 0 := fun h => coprime (h ▸ dvd_zero _)
  have main : (shift p).factorization p.val = a p-1 := by
    change (e p * nearWindowBox S a p pad).factorization p.val = _
    rw [Nat.factorization_mul epos (nearWindowBox_pos S hs a p pad).ne',Finsupp.add_apply,
      nearWindowBox_factorization S hs a p p pad,if_pos rfl,
      Nat.factorization_eq_zero_of_not_dvd coprime,zero_add]
  have oneMissing : ¬ p.val^(a p) ∣ shift p := by
    intro h
    have bound := (prime.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero epos (nearWindowBox_pos S hs a p pad).ne')).mp h
    change a p ≤ (shift p).factorization p.val at bound
    rw [main] at bound
    omega
  have other : p.val^(a p) ∣ ∑ q ∈ active.erase p, shift q := by
    apply dvd_sum
    intro q hq
    have diff : p ≠ q := (mem_erase.mp hq).1.symm
    apply dvd_mul_of_dvd_right _ _
    apply (prime.pow_dvd_iff_le_factorization (nearWindowBox_pos S hs a q pad).ne').mpr
    rw [nearWindowBox_factorization S hs a q p pad,if_neg diff]
    exact Nat.le_add_right _ _
  intro sumDvd
  change p.val^(a p) ∣ ∑ q ∈ active, shift q at sumDvd
  rw [← sum_erase_add active shift hp] at sumDvd
  exact oneMissing ((Nat.dvd_add_iff_right other).mpr sumDvd)

/-- If every active position is a near position of this target, any
conductor multiplying the shift sum into the target must contain each
of the active primes. -/
theorem nearWindowActivePrimeDividesConductor (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad e : S → ℕ) (active : Finset S) (p : S) (hp : p ∈ active)
    (present : 0 < a p) (coprime : ¬ p.val ∣ e p) (f : ℕ)
    (divides : index S a ∣ f * ∑ q ∈ active, e q * nearWindowBox S a q pad) : p.val ∣ f := by
  have prime := hs p p.property
  have power : p.val^(a p) ∣ index S a :=
    (prime.pow_dvd_iff_le_factorization (indexPos hs a).ne').mpr (by rw [indexFactor hs])
  by_contra nf
  have co : (p.val^(a p)).Coprime f := (prime.coprime_iff_not_dvd.mpr nf).pow_left _
  exact nearWindowShiftsDropPrime S hs a pad e active p hp present coprime
    (co.dvd_of_dvd_mul_left (power.trans divides))

/-- The carry estimate bounds the valuation by the valuation of *each*
active box, including boxes tied at the minimum. The additive loss is at
most the number of available labelled positions. -/
theorem windowShiftFactorizationBound {I : Type} (p N : ℕ) (prime : p.Prime)
    (active : List I) (length : active.length ≤ N)
    (H e : I → ℕ) (P : I → Polynomial ℤ)
    (positive : ∀ i ∈ active, 0 < H i)
    (support : ∀ i ∈ active, e i ∈ (P i).support ∧ e i ≠ 0)
    (residues : ∀ i ∈ active, ∀ t ∈ (P i).support, t ≠ 0 →
      t * (H i / p^(H i).factorization p) ≡ 1 [MOD p^(N+1)])
    (i : I) (hi : i ∈ active) :
    ((active.map fun j => e j * H j).sum).factorization p ≤ (H i).factorization p + N := by
  let vlist := active.map fun j => (H j).factorization p
  have vne : vlist ≠ [] := by simpa [vlist] using List.ne_nil_of_mem hi
  obtain ⟨v,hv⟩ : ∃ v, vlist.min? = some v := by
    cases ex : vlist.min? with
    | none => exact (vne (List.min?_eq_none_iff.mp ex)).elim
    | some v => exact ⟨v,rfl⟩
  have ⟨inList,lowest⟩ := List.min?_eq_some_iff.mp hv
  obtain ⟨j,hj,hjv⟩ := List.mem_map.mp inList
  have low (j : I) (hj : j ∈ active) : v ≤ (H j).factorization p :=
    lowest _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have carry := tiedFilterShifts p N v prime active length H e P positive support residues low ⟨j,hj,hjv⟩
  let A := (active.map fun j => e j * H j).sum
  have hp : 0 < A := by
    apply List.sum_pos
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      exact Nat.mul_pos (Nat.pos_of_ne_zero (support k hk).2) (positive k hk)
    · simpa using List.ne_nil_of_mem hi
  have lowestA : v ≤ A.factorization p := (prime.pow_dvd_iff_le_factorization hp.ne').mp carry.1
  let k := A.factorization p - v
  have top : v + k = A.factorization p := Nat.add_sub_of_le lowestA
  have hdiv : p^(v+k) ∣ A := by
    rw [top]
    exact (prime.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  have hcarry := carry.2 k hdiv
  have hk : k ≤ k*(p-1) := by
    simpa using Nat.mul_le_mul_left k (show 1 ≤ p-1 from by have := prime.two_le; omega)
  change A.factorization p ≤ _
  have := low i hi
  omega

/-- A target dividing a conductor times a sum of shifts forces each active
box to contain all its prime powers up to the conductor and carry losses.
Thus one sufficiently deficient coordinate excludes a box. -/
theorem windowExcludeDeficientBox {I : Type} (p N Q f : ℕ) (prime : p.Prime)
    (hQ : Q ≠ 0) (hf : f ≠ 0) (active : List I) (length : active.length ≤ N)
    (H e : I → ℕ) (P : I → Polynomial ℤ)
    (positive : ∀ i ∈ active, 0 < H i)
    (support : ∀ i ∈ active, e i ∈ (P i).support ∧ e i ≠ 0)
    (residues : ∀ i ∈ active, ∀ t ∈ (P i).support, t ≠ 0 →
      t * (H i / p^(H i).factorization p) ≡ 1 [MOD p^(N+1)])
    (divides : Q ∣ f * (active.map fun j => e j * H j).sum)
    (i : I) (hi : i ∈ active) :
    Q.factorization p ≤ (H i).factorization p + f.factorization p + N := by
  let A := (active.map fun j => e j * H j).sum
  have hp : 0 < A := by
    apply List.sum_pos
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      exact Nat.mul_pos (Nat.pos_of_ne_zero (support k hk).2) (positive k hk)
    · simpa using List.ne_nil_of_mem hi
  have b := (Nat.factorization_le_iff_dvd hQ (Nat.mul_ne_zero hf hp.ne')).mpr divides p
  rw [Nat.factorization_mul hf hp.ne',Finsupp.add_apply] at b
  have h := windowShiftFactorizationBound p N prime active length H e P positive support residues i hi
  change A.factorization p ≤ _ at h
  omega

end ArticleI.Manuscript
