import BandTruncation

/-! Exact decomposition of a finite boundary support into labelled groups. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

/-- Assign each supported term once, even when it belongs to several
regions. Empty regions contribute the zero polynomial. -/
theorem partitionBandSupport {S J : Type} [Fintype J] (P : MvPolynomial S K)
    (region : J → (S →₀ ℕ) → Prop)
    (cover : ∀ a ∈ P.support, ∃ j, region j a) :
    ∃ E : J → MvPolynomial S K, P = ∑ j, E j ∧
      (∀ j a, a ∈ (E j).support → a ∈ P.support ∧ region j a) ∧
      (∀ j k, j ≠ k → Disjoint (E j).support (E k).support) := by
  let label (a : S →₀ ℕ) : Option J :=
    if h : a ∈ P.support then some (Classical.choose (cover a h)) else none
  let E (j : J) : MvPolynomial S K :=
    ∑ a ∈ P.support, monomial a (if label a = some j then P.coeff a else 0)
  have read (j : J) (a : S →₀ ℕ) : (E j).coeff a =
      if label a = some j then P.coeff a else 0 := by
    classical
    by_cases h : a ∈ P.support
    · simp [E,coeff_sum,coeff_monomial,h]
    · have z := notMem_support_iff.mp h
      simp [E,coeff_sum,coeff_monomial,h,z]
  have locate (j : J) (a : S →₀ ℕ) (h : a ∈ (E j).support) :
      a ∈ P.support ∧ label a = some j := by
    rw [mem_support_iff,read] at h
    split at h
    next e => exact ⟨mem_support_iff.mpr h,e⟩
    next => exact (h rfl).elim
  refine ⟨E,?_,?_,?_⟩
  · ext a
    rw [coeff_sum]
    simp_rw [read]
    by_cases h : a ∈ P.support
    · simp only [label,dif_pos h,Option.some.injEq]
      simp
    · simp [notMem_support_iff.mp h]
  · intro j a h
    obtain ⟨hs,e⟩ := locate j a h
    have same : Classical.choose (cover a hs) = j := by simpa only [label,dif_pos hs,Option.some.injEq] using e
    exact ⟨hs,same ▸ Classical.choose_spec (cover a hs)⟩
  · intro j k ne
    exact disjoint_left.mpr fun a hj hk => ne (Option.some.inj
      ((locate j a hj).2.symm.trans (locate k a hk).2))

/-- The concrete polynomial remainder inherits a decomposition from the
cover by band regions, with only denominator-supported shifts. -/
theorem groupBandRemainder {S J : Type} [Fintype J] (D A U B : MvPowerSeries S K)
    (P : MvPolynomial S K) (boundary : (P : MvPowerSeries S K) = A-D*U)
    (w : (S →₀ ℕ) → ℝ) (add : ∀ a b, w (a+b) = w a + w b)
    (L E : ℝ) (nonneg : ∀ a, 0 ≤ w a)
    (eq : A = D * B)
    (trunc : ∀ a, MvPowerSeries.coeff a U =
      if w a < L then MvPowerSeries.coeff a B else 0)
    (numerator : ∀ a, MvPowerSeries.coeff a A ≠ 0 → w a ≤ L+E)
    (denominator : ∀ a, MvPowerSeries.coeff a D ≠ 0 → w a ≤ E)
    (region : J → (S →₀ ℕ) → Prop)
    (band : ∀ a, L ≤ w a → w a ≤ L+E → MvPowerSeries.coeff a B ≠ 0 →
      ∃ j, region j a) :
    ∃ Q : J → MvPolynomial S K, P = ∑ j, Q j ∧
      (∀ j a, a ∈ (Q j).support → a ∈ P.support ∧
        ∃ d b, d+b = a ∧ MvPowerSeries.coeff d D ≠ 0 ∧
          MvPowerSeries.coeff b B ≠ 0 ∧ L ≤ w b ∧ w b ≤ L+E ∧ region j b) ∧
      (∀ j k, j ≠ k → Disjoint (Q j).support (Q k).support) := by
  apply partitionBandSupport
  intro a ha
  have hn : MvPowerSeries.coeff a (A-D*U) ≠ 0 := by
    rw [← boundary, MvPolynomial.coeff_coe]
    exact mem_support_iff.mp ha
  obtain ⟨d,b,e,hd,hb,hl,hh,j,hj⟩ :=
    bandRemainderFromCaps D A U B w add L E nonneg eq trunc numerator denominator
      (fun b => ∃ j, region j b) band hn
  exact ⟨j,d,b,e,hd,hb,hl,hh,hj⟩

/-- Removing a common coordinatewise lower bound preserves the
polynomial identity and bounds the degree by the translated support. -/
theorem removeBandMonomial {S : Type} (P : MvPolynomial S K)
    (b : S →₀ ℕ) (H : ℕ) (lower : ∀ a ∈ P.support, b ≤ a)
    (cost : ∀ a ∈ P.support, (a-b).sum (fun _ n => n) ≤ H) :
    ∃ Q : MvPolynomial S K, P = monomial b 1 * Q ∧ Q.totalDegree ≤ H := by
  classical
  let Q : MvPolynomial S K := ∑ a ∈ P.support, monomial (a-b) (P.coeff a)
  refine ⟨Q,?_,?_⟩
  · rw [show monomial b 1 * Q = ∑ a ∈ P.support,
        monomial b 1 * monomial (a-b) (P.coeff a) by simp only [Q,mul_sum]]
    conv_lhs => rw [P.as_sum]
    apply sum_congr rfl
    intro a ha
    rw [monomial_mul,one_mul,add_comm b,tsub_add_cancel_of_le (lower a ha)]
  · apply totalDegree_finsetSum_le
    exact fun a ha => (totalDegree_monomial_le _ _).trans (cost a ha)

/-- A nonempty group of coordinate diameter at most H admits the
coordinatewise minimum as a common shift. Its translated polynomial
has total degree at most the number of coordinates times H. -/
theorem removeBandMinimum {S : Type} [Fintype S] (P : MvPolynomial S K)
    (occupied : P.support.Nonempty) (H : ℕ)
    (diameter : ∀ a ∈ P.support, ∀ b ∈ P.support, ∀ p : S, a p ≤ b p + H) :
    ∃ (m : S →₀ ℕ) (Q : MvPolynomial S K),
      (∀ p : S, ∃ a ∈ P.support, a p = m p) ∧
      (∀ a ∈ P.support, m ≤ a) ∧ P = monomial m 1 * Q ∧
      Q.totalDegree ≤ Fintype.card S * H := by
  classical
  have ex (p : S) := P.support.exists_min_image (fun a => a p) occupied
  choose v hv smallest using ex
  let m : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => v p p)
  have read (p : S) : m p = v p p := by simp [m]
  have lower (a : S →₀ ℕ) (ha : a ∈ P.support) : m ≤ a := by
    intro p
    rw [read]
    exact smallest p a ha
  have cost (a : S →₀ ℕ) (ha : a ∈ P.support) :
      (a-m).sum (fun _ n => n) ≤ Fintype.card S * H := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc
      ∑ p : S, (a-m) p ≤ ∑ _p : S, H := by
        apply sum_le_sum
        intro p _
        rw [Finsupp.tsub_apply,read]
        exact Nat.sub_le_iff_le_add.mpr (by simpa [add_comm] using diameter a ha (v p) (hv p) p)
      _ = Fintype.card S * H := by simp
  obtain ⟨Q,hQ,hdegree⟩ := removeBandMonomial P m _ lower cost
  exact ⟨m,Q,fun p => ⟨v p,hv p,(read p).symm⟩,lower,hQ,hdegree⟩

end ArticleI.Manuscript
