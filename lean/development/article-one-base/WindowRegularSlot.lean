import WindowExterior

/-! The regular-slot step from sieved data to the exact indices. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- After a minimal block has exactly one exterior regular copy, the
sieve and labelled filter exclusions give the original dilation and
Taylor index formulas. A left label names one near position of this
slot. The right labels name all other positions, including repeated
box sizes. A deficient coordinate excludes each active right label. -/
theorem windowRecoverRegularSlot {I : Type} (S : Alphabet) (hs : PrimeSet S)
    (a : S →₀ ℕ) (pad : S → ℕ) (N Hmax u f t s : ℕ)
    (up : 0 < u) (fp : 0 < f) (tp : 0 < t) (sp : 0 < s)
    (smooth : s.primeFactors ⊆ S) (conductorSmooth : (f*s).primeFactors ⊆ S)
    (padded : ∀ q : S, Hmax < q.val^(pad q+1)) (padding : ∀ q : S, 0 < pad q)
    (exterior : ∀ p : S, 0 < a p → ¬ f*s ∣ nearWindowBox S a p pad)
    (uCoprime : ∀ p : S, ¬ p.val ∣ u)
    (seedNonzero : ∀ p : S, p.val ∣ f → ¬ p.val ∣ t)
    (active : Finset (S ⊕ I)) (length : active.card ≤ N)
    (Hother : I → ℕ) (e : S ⊕ I → ℕ) (P : S ⊕ I → Polynomial ℤ)
    (present : ∀ p : S, Sum.inl p ∈ active → 0 < a p)
    (positive : ∀ i ∈ active, 0 < Sum.elim (fun p => nearWindowBox S a p pad) Hother i)
    (support : ∀ i ∈ active, e i ∈ (P i).support ∧ e i ≠ 0)
    (residues : ∀ (p : S) i, i ∈ active → ∀ k ∈ (P i).support, k ≠ 0 →
      let H := Sum.elim (fun q => nearWindowBox S a q pad) Hother i
      k * (H / p.val^H.factorization p.val) ≡ 1 [MOD p.val^(N+1)])
    (deficient : ∀ i : I, Sum.inr i ∈ active →
      ∃ p : S, (Hother i).factorization p.val + f.factorization p.val+N < a p)
    (sieve : Hmax < f * (s / s.gcd (index S a)) →
      ¬ u*index S a ≡ (∑ i ∈ active, e i*Sum.elim (fun p => nearWindowBox S a p pad) Hother i) [MOD s])
    (identity : u * index S a =
      (∑ i ∈ active, e i * Sum.elim (fun p => nearWindowBox S a p pad) Hother i) + t*s) :
    ∃ T : Finset S, (∀ p : S, Sum.inl p ∈ active ↔ p ∈ T) ∧
      (∀ i : I, Sum.inr i ∉ active) ∧
      (∀ p ∈ T, 0 < a p ∧ p.val ∣ f) ∧
      let b := ∏ p ∈ T, p.val
      s = index S a/b ∧
      t = b*u - (b * ∑ p ∈ T, e (Sum.inl p) * nearWindowBox S a p pad)/index S a := by
  let H := Sum.elim (fun p => nearWindowBox S a p pad) Hother
  let Q := index S a
  let A := ∑ i ∈ active, e i * H i
  change u*Q = A+t*s at identity
  have ext := windowExteriorRegularDivisor S hs a pad s f Hmax A t u sp fp conductorSmooth
    padded exterior sieve identity
  have fA : Q ∣ f*A := by
    have fd : Q ∣ f*(t*s) := ext.trans (by
      rw [← mul_assoc,mul_comm f t,mul_assoc]
      exact dvd_mul_left _ _)
    have fq : Q ∣ f*(u*Q) := by
      rw [← mul_assoc]
      exact dvd_mul_left _ _
    rw [identity,mul_add] at fq
    exact (Nat.dvd_add_iff_left fd).mpr fq
  let lefts : Finset (S ⊕ I) := univ.map ⟨Sum.inl,Sum.inl_injective⟩
  have sub : active ⊆ lefts := windowRestrictActivePositions S hs a N f fp.ne'
    active lefts H e P length positive support residues (by
      intro i hi hlo
      cases i with
      | inl p => exact (hlo (mem_map.mpr ⟨p,mem_univ _,rfl⟩)).elim
      | inr i => exact deficient i hi) fA
  have noRight (i : I) : Sum.inr i ∉ active := by
    intro hi
    obtain ⟨p,_,h⟩ := mem_map.mp (sub hi)
    change (Sum.inl p : S ⊕ I) = Sum.inr i at h
    cases h
  let T : Finset S := univ.filter (fun p : S => Sum.inl p ∈ active)
  let wrap : S ↪ S ⊕ I := ⟨Sum.inl,Sum.inl_injective⟩
  have align (p : S) : Sum.inl p ∈ active ↔ p ∈ T := by simp [T]
  have Tg : T.map wrap = active := by
    ext i
    cases i with
    | inl p => simp [wrap,align]
    | inr i => simp [wrap,noRight i]
  let e' (p : S) := e (Sum.inl p)
  have read : A = ∑ p ∈ T, e' p * nearWindowBox S a p pad := by
    dsimp only [A]
    rw [← Tg,sum_map]
    rfl
  have good (p : S) (hp : p ∈ T) : 0 < a p := present p ((align p).mpr hp)
  have unit (p : S) (hp : p ∈ T) : ¬ p.val ∣ e' p := by
    have act := (align p).mpr hp
    exact windowFilterDegreeUnit (hs p p.property)
      (residues p (Sum.inl p) act _ (support _ act).1 (support _ act).2)
  have hasPrime (p : S) (hp : p ∈ T) : p.val ∣ f :=
    nearWindowActivePrimeDividesConductor S hs a pad e' T p hp (good p hp) (unit p hp)
      f (read ▸ fA)
  refine ⟨T,align,noRight,fun p hp => ⟨good p hp,hasPrime p hp⟩,?_⟩
  exact recoverWindowIndices S hs a pad e' T u f t s up fp tp sp smooth good unit padding
    uCoprime seedNonzero ext (read ▸ identity)

end ArticleI.Manuscript
