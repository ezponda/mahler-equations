import WindowLabelledCarries
import WindowSeedSupport

/-! Regular target recovery on the canonical tagged cover. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet} {I : Type} [Fintype I] {J : ℕ} {a : I → S →₀ ℕ}
variable {L δ m C₁ : ℝ} {K : ℕ}

/-- A labelled sum without a seed cannot explain a positive target,
since any active near prime would have to divide one. -/
theorem TaggedCoverAt.noPureShifts (cover : TaggedCoverAt S J a L δ m C₁ K) (hs : PrimeSet S)
    (i : I) (N u : ℕ) (up : 0 < u) (budget : N ≤ K)
    (active : Finset (WindowBoxTag S J I)) (count : active.card ≤ N)
    (inside : active ⊆ windowBoxPositions S J a δ m)
    (e : WindowBoxTag S J I → ℕ) (P : WindowBoxTag S J I → Polynomial ℤ)
    (support : ∀ h ∈ active, e h ∈ (P h).support ∧ e h ≠ 0)
    (residues : ∀ (p : S) h, h ∈ active → ∀ d ∈ (P h).support, d ≠ 0 →
      let B := windowBoxSize S a L δ m h
      d*(B/p.val^B.factorization p.val) ≡ 1 [MOD p.val^(N+1)]) :
    u*index S (a i) ≠ ∑ h ∈ active, e h*windowBoxSize S a L δ m h := by
  intro eq
  have div : index S (a i) ∣ 1 * ∑ h ∈ active, e h*windowBoxSize S a L δ m h := by
    rw [one_mul,← eq]
    exact dvd_mul_left _ _
  obtain ⟨T,_,take,sum⟩ := cover.carries hs i N 1 Nat.one_pos
    (by simpa only [Nat.factorization_one,Finsupp.zero_apply,zero_add] using fun _ => budget)
    active count inside e P support residues div
  have empty : T = ∅ := by
    by_contra no
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr no
    exact (hs p p.property).not_dvd_one (take p hp).2.2
  rw [sum,empty,sum_empty] at eq
  exact (Nat.mul_pos up (indexPos hs _)).ne' eq

/-- Convert the real sieve threshold (L^delta/f_ast) to the exact
integer threshold needed by the near-box quotient argument. -/
theorem conductorIntegerSieveThreshold {L δ : ℝ} (Lp : 0 ≤ L)
    {f fstar h : ℕ} (fp : 0 < fstar) (ff : f ≤ fstar)
    (outside : ⌊L^δ⌋₊ < f*h) :
    ⌊L^δ/(fstar:ℝ)⌋₊ < h := by
  by_contra! hsmall
  have out := Nat.lt_floor_add_one (L^δ)
  have out' : L^δ < (f*h : ℕ) := out.trans_le (by exact_mod_cast outside)
  have r : 0 ≤ L^δ/(fstar:ℝ) := by positivity
  have lo : (h:ℝ) ≤ L^δ/(fstar:ℝ) :=
    (show (h:ℝ) ≤ (⌊L^δ/(fstar:ℝ)⌋₊:ℝ) by exact_mod_cast hsmall).trans (Nat.floor_le r)
  have h₁ := (le_div_iff₀ (by exact_mod_cast fp : 0 < (fstar:ℝ))).mp lo
  have h₂ : (f:ℝ)*(h:ℝ) ≤ (fstar:ℝ)*(h:ℝ) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ff) (Nat.cast_nonneg _)
  rw [Nat.cast_mul] at out'
  linarith

/-- The arithmetic of a regular slot, retaining the actual Taylor
index and the actual near-box labels. -/
theorem TaggedCoverAt.regularSlot (cover : TaggedCoverAt S J a L δ m C₁ K) (hs : PrimeSet S)
    (i : I) (N u s t : ℕ) (up : 0 < u) (sp : 0 < s) (tp : 0 < t)
    (label : IntegralSeedLabel) (nonzero : PowerSeries.coeff t label.series ≠ 0)
    (smooth : s.primeFactors ⊆ S) (condSmooth : label.conductor.primeFactors ⊆ S)
    (exterior : ∀ h ∈ windowBoxPositions S J a δ m,
      ¬ label.conductor*s ∣ windowBoxSize S a L δ m h)
    (budget : ∀ p : S, label.conductor.factorization p.val+N ≤ K)
    (coprime : ∀ p : S, ¬ p.val ∣ u)
    (active : Finset (WindowBoxTag S J I)) (count : active.card ≤ N)
    (inside : active ⊆ windowBoxPositions S J a δ m)
    (e : WindowBoxTag S J I → ℕ) (P : WindowBoxTag S J I → Polynomial ℤ)
    (support : ∀ h ∈ active, e h ∈ (P h).support ∧ e h ≠ 0)
    (residues : ∀ (p : S) h, h ∈ active → ∀ d ∈ (P h).support, d ≠ 0 →
      let B := windowBoxSize S a L δ m h
      d*(B/p.val^B.factorization p.val) ≡ 1 [MOD p.val^(N+1)])
    (sieve : ⌊L^δ⌋₊ < label.conductor*(s/s.gcd (index S (a i))) →
      ¬ u*index S (a i) ≡ (∑ h ∈ active, e h*windowBoxSize S a L δ m h) [MOD s])
    (balance : u*index S (a i) = (∑ h ∈ active, e h*windowBoxSize S a L δ m h)+t*s) :
    ∃ T : Finset S, T.map (windowNearEmbedding S J i) = active ∧
      (∀ p ∈ T, 0 < a i p ∧ p.val ∣ label.conductor) ∧
      let b := ∏ p ∈ T, p.val
      s = index S (a i)/b ∧ t = b*u-(b*∑ h ∈ active, e h*windowBoxSize S a L δ m h)/index S (a i) := by
  let f := label.conductor
  let A := ∑ h ∈ active, e h*windowBoxSize S a L δ m h
  let Q := index S (a i)
  have fp : 0 < f := label.conductor_pos
  have fs : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset condSmooth smooth
  have close : Q ∣ f*s := windowExteriorRegularDivisor S hs (a i) (windowPadding S L δ)
    s f ⌊L^δ⌋₊ A t u sp fp fs cover.padPowers
    (fun p pp => exterior (.inr (i,p)) (by simp [windowBoxPositions,pp])) sieve balance
  have shift : Q ∣ f*A := by
    have d : Q ∣ f*(t*s) := close.trans (by
      rw [← mul_assoc,mul_comm f t,mul_assoc]
      exact dvd_mul_left _ _)
    have h : Q ∣ f*(u*Q) := by rw [← mul_assoc]; exact dvd_mul_left _ _
    rw [balance,mul_add] at h
    exact (Nat.dvd_add_iff_left d).mpr h
  obtain ⟨T,tag,take,sum⟩ := cover.carries hs i N f fp budget active count inside e P support residues shift
  have seed (p : S) (div : p.val ∣ f) : ¬ p.val ∣ t := by
    intro ht
    have d := Nat.dvd_gcd ht div
    rw [(label.nonzeroCoprime nonzero).gcd_eq_one] at d
    exact (hs p p.property).not_dvd_one d
  have coeff := recoverWindowIndices S hs (a i) (windowPadding S L δ)
    (fun p => e (.inr (i,p))) T u f t s up fp tp sp smooth (fun p hp => (take p hp).1)
    (fun p hp => (take p hp).2.1) cover.padPos coprime seed close (sum ▸ balance)
  refine ⟨T,tag,fun p hp => ⟨(take p hp).1,(take p hp).2.2⟩,?_⟩
  rw [sum]
  exact coeff

end ArticleI.Manuscript
