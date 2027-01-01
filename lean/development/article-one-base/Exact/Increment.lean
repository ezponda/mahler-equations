import Exact.Eliminate

/-! Drop one denominator prime without factoring any operator section.
All twists are kept as labelled unknowns in a finite linear system. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {p : ℕ}

theorem smallerAlphabet (hs : PrimeSet S) (p : ℕ) : PrimeSet (S.erase p) :=
  fun _ h => hs _ (mem_erase.mp h).2

theorem smallerIndex (hs : PrimeSet S) {a : S →₀ ℕ} (h : ¬ p ∣ index S a) :
    ∃ b : ↥(S.erase p) →₀ ℕ, index (S.erase p) b = index S a := by
  apply indexCovers (smallerAlphabet hs p) (indexPos hs a)
  intro r hr
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨t,_,e⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
  have g : r = t.val := (Nat.prime_dvd_prime_iff_eq pr (hs _ t.property)).mp
    (pr.dvd_of_dvd_pow e)
  exact mem_erase.mpr ⟨fun ne => h (ne ▸ d),g.symm ▸ t.property⟩

def increment (f : Series) (g : Rot p) := rotate g f - f

theorem incrementZero (f : Series) (g : Rot p) :
    PowerSeries.constantCoeff (increment f g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,increment,map_sub]
  change PowerSeries.coeff 0 (PowerSeries.rescale (rootVal p g) f) - _ = _
  rw [PowerSeries.coeff_rescale,pow_zero,one_mul,sub_self]

theorem incrementOp (hs : PrimeSet S) (P : MvPolynomial S K) (f : Series) (g : Rot p) :
    increment (applyOp S P f) g =
      ∑ a ∈ P.support, P.coeff a • V (index S a) (increment f (g^(index S a))) := by
  rw [increment,applyOp,map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_smul,rotateDilate g (indexPos hs i),← smul_sub,increment]
  simp only [Vexpand (indexPos hs i).ne',map_sub]

theorem addRow {ι : Type} (s : Finset ι) (A B : ι → MvPolynomial S K) (f : ι → Series) :
    rowOp S s (fun j => A j+B j) f = rowOp S s A f + rowOp S s B f := by
  simp only [rowOp,opAdd,sum_add_distrib]

theorem isolateRow {ι : Type} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (Q : MvPolynomial S K) (f : ι → Series) :
    rowOp S s (fun j => if i = j then Q else 0) f = applyOp S Q (f i) := by
  rw [rowOp,sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Ne.symm ne,opZero]
  · simp [hi]

set_option maxHeartbeats 850000
theorem lowerTerms (hs : PrimeSet S) (P : MvPolynomial S K) (f : Series)
    (s : Finset (Rot p)) (g : Rot p)
    (closed : ∀ d : ℕ, g^d ∈ s)
    (lower : ∀ d : ℕ, p ∣ d → increment f (g^d) ∈ family (smallerAlphabet hs p))
    (t : Finset (S →₀ ℕ)) (absent : 0 ∉ t) :
    ∃ A : Rot p → MvPolynomial ↥(S.erase p) K,
      (∀ j, constantCoeff (A j) = 0) ∧
      (∑ a ∈ t, P.coeff a • V (index S a) (increment f (g^(index S a)))) -
      rowOp (S.erase p) s A (increment f) ∈ family (smallerAlphabet hs p) := by
  let ht := smallerAlphabet hs p
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp [rowOp,opZero]⟩
  | @insert a t ha ih =>
    obtain ⟨A,z,mem⟩ := ih (fun h => absent (mem_insert_of_mem h))
    rw [sum_insert ha]
    let d := index S a
    by_cases h : p ∣ d
    · refine ⟨A,z,?_⟩
      rw [add_sub_assoc]
      exact (family ht).add_mem ((family ht).smul_mem _ (dilationFamily ht
        (indexPos hs a) (lower d h))) mem
    obtain ⟨b,e⟩ := smallerIndex hs h
    have ne : b ≠ 0 := by
      intro u
      rw [u] at e
      have g : a = 0 := indexInj hs (by rw [← e]; simp [index])
      exact absent (mem_insert.mpr (Or.inl g.symm))
    let Q := C (P.coeff a) * monomial b 1
    let B := fun j => if g^d = j then Q else 0
    refine ⟨fun j => B j + A j,?_,?_⟩
    · intro j
      rw [map_add,z,add_zero]
      unfold B
      split
      · simp [Q,constantCoeff_monomial,ne]
      · simp
    rw [addRow,show rowOp (S.erase p) s B (increment f) = applyOp (S.erase p) Q
      (increment f (g^d)) from isolateRow s (g^d) (closed d) Q (increment f)]
    rw [show Q = C (P.coeff a) * monomial b 1 from rfl,opMul ht _ _ (incrementZero _ _),
      opC,opMonomial,e,add_sub_add_left_eq_sub]
    exact mem

theorem incrementSystem (hp : p.Prime) (hs : PrimeSet S) (P : MvPolynomial S K)
    (nz : constantCoeff P ≠ 0) {f : Series} (hr : applyOp S P f ∈ seedSpace)
    (s : Finset (Rot p)) (closed : ∀ g ∈ s, ∀ d : ℕ, g^d ∈ s)
    (lower : ∀ g ∈ s, ∀ d : ℕ, p ∣ d → increment f (g^d) ∈ family (smallerAlphabet hs p)) :
    ∀ g ∈ s, increment f g ∈ family (smallerAlphabet hs p) := by
  let ht := smallerAlphabet hs p
  have nc : P.coeff 0 ≠ 0 := by rw [constantCoeff_eq] at nz; exact nz
  have one (g : Rot p) : ∃ A : Rot p → MvPolynomial ↥(S.erase p) K, g ∈ s →
      (∀ j ∈ s, constantCoeff (A j) ≠ 0 ↔ g = j) ∧
      rowOp (S.erase p) s A (increment f) ∈ family ht := by
    by_cases hg : g ∈ s
    · obtain ⟨A,z,m⟩ := lowerTerms hs P f s g (closed g hg) (lower g hg)
        (P.support.erase 0) (notMem_erase _ _)
      let B := fun j => if g = j then C (P.coeff 0) else (0 : MvPolynomial ↥(S.erase p) K)
      refine ⟨fun j => A j+B j,fun _ => ⟨?_,?_⟩⟩
      · intro j _
        rw [map_add,z,zero_add]
        unfold B
        by_cases e : g = j <;> simp [e,nc]
      have r : increment (applyOp S P f) g ∈ family ht :=
        seedsInFamily ht (seedSpace.sub_mem (rotateSeedSpace hp g hr) hr)
      rw [incrementOp hs,← sum_erase_add _ _ (mem_support_iff.mpr nc),
        show index S 0 = 1 by simp [index],pow_one,Vone] at r
      rw [addRow,show rowOp (S.erase p) s B (increment f) =
        applyOp (S.erase p) (C (P.coeff 0)) (increment f g) from isolateRow s g hg (C (P.coeff 0)) (increment f),opC]
      have u := (family ht).sub_mem r m
      rw [show ∀ x y z : Series, x+y-(x-z)=z+y by intros; abel] at u
      exact u
    · exact ⟨fun _ => 0,fun h => (hg h).elim⟩
  choose A a using one
  exact eliminateSystem ht s (increment f) (incrementZero f) A
    (fun g hg => (a g hg).1) (fun g hg => (a g hg).2)
end ArticleI
