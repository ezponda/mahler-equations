import WindowRegularSlot
import WindowTaggedCover

/-! Carries with the original box labels, without identifying equal box sizes. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet} {H : Type}

/-- If the conductor times a sum of active shifts is divisible by a
target, all its positions come from the target's own near labels. -/
theorem labelledNearCarries (hs : PrimeSet S) (a : S →₀ ℕ) (pad : S → ℕ)
    (N f : ℕ) (fp : 0 < f) (near : S ↪ H)
    (active : Finset H) (count : active.card ≤ N)
    (box e : H → ℕ) (P : H → Polynomial ℤ)
    (nearBox : ∀ p : S, box (near p) = nearWindowBox S a p pad)
    (present : ∀ p : S, near p ∈ active → 0 < a p)
    (positive : ∀ h ∈ active, 0 < box h)
    (support : ∀ h ∈ active, e h ∈ (P h).support ∧ e h ≠ 0)
    (residues : ∀ (p : S) h, h ∈ active → ∀ d ∈ (P h).support, d ≠ 0 →
      d*(box h/p.val^(box h).factorization p.val) ≡ 1 [MOD p.val^(N+1)])
    (deficient : ∀ h ∈ active, h ∉ Set.range near → ∃ p : S,
      (box h).factorization p.val+f.factorization p.val+N < a p)
    (divides : index S a ∣ f * ∑ h ∈ active, e h*box h) :
    ∃ T : Finset S, T.map near = active ∧
      (∀ p ∈ T, 0 < a p ∧ ¬ p.val ∣ e (near p) ∧ p.val ∣ f) ∧
      ∑ h ∈ active, e h*box h = ∑ p ∈ T, e (near p)*nearWindowBox S a p pad := by
  let allowed := univ.map near
  have sub : active ⊆ allowed := windowRestrictActivePositions S hs a N f fp.ne'
    active allowed box e P count positive support residues (by
      intro h hh bad
      apply deficient h hh
      rintro ⟨p,rfl⟩
      exact bad (mem_map.mpr ⟨p,mem_univ _,rfl⟩)) divides
  let T : Finset S := univ.filter (fun p => near p ∈ active)
  have read : T.map near = active := by
    ext h
    constructor
    · rintro hh
      obtain ⟨p,ht,rfl⟩ := mem_map.mp hh
      exact (mem_filter.mp ht).2
    · intro hh
      obtain ⟨p,_,rfl⟩ := mem_map.mp (sub hh)
      exact mem_map.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  have eq : ∑ h ∈ active, e h*box h = ∑ p ∈ T, e (near p)*nearWindowBox S a p pad := by
    rw [← read,sum_map]
    simp only [nearBox]
  refine ⟨T,read,?_,eq⟩
  intro p hp
  have activeP := (mem_filter.mp hp).2
  have unit := windowFilterDegreeUnit (hs p p.property)
    (residues p (near p) activeP (e (near p)) (support _ activeP).1 (support _ activeP).2)
  exact ⟨present p activeP,unit,nearWindowActivePrimeDividesConductor S hs a pad
    (e ∘ near) T p hp (present p activeP) unit f (eq ▸ divides)⟩

/-- Apply the carry lemma to a canonical catalogue. Only the deficit
size depends on the bound for conductors. -/
theorem TaggedCoverAt.carries {I : Type} [Fintype I] {J : ℕ} {a : I → S →₀ ℕ}
    {L δ m C₁ : ℝ} {K : ℕ} (cover : TaggedCoverAt S J a L δ m C₁ K) (hs : PrimeSet S)
    (i : I) (N f : ℕ) (fp : 0 < f) (cost : ∀ p : S, f.factorization p.val+N ≤ K)
    (active : Finset (WindowBoxTag S J I)) (count : active.card ≤ N)
    (inside : active ⊆ windowBoxPositions S J a δ m)
    (e : WindowBoxTag S J I → ℕ) (P : WindowBoxTag S J I → Polynomial ℤ)
    (support : ∀ h ∈ active, e h ∈ (P h).support ∧ e h ≠ 0)
    (residues : ∀ (p : S) h, h ∈ active → ∀ d ∈ (P h).support, d ≠ 0 →
      let B := windowBoxSize S a L δ m h
      d*(B/p.val^B.factorization p.val) ≡ 1 [MOD p.val^(N+1)])
    (divides : index S (a i) ∣ f * ∑ h ∈ active, e h*windowBoxSize S a L δ m h) :
    ∃ T : Finset S, T.map (windowNearEmbedding S J i) = active ∧
      (∀ p ∈ T, 0 < a i p ∧ ¬ p.val ∣ e (.inr (i,p)) ∧ p.val ∣ f) ∧
      ∑ h ∈ active, e h*windowBoxSize S a L δ m h =
        ∑ p ∈ T, e (.inr (i,p))*nearWindowBox S (a i) p (windowPadding S L δ) := by
  apply labelledNearCarries hs (a i) (windowPadding S L δ) N f fp (windowNearEmbedding S J i)
    active count (windowBoxSize S a L δ m) e P (fun _ => rfl) _ _
    support residues _ divides
  · intro p hp
    have mem : (i,p) ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) :=
      (inr_mem_disjSum).mp (inside hp)
    exact (mem_filter.mp mem).2
  · exact fun h hh => cover.positive h (inside hh)
  · intro h ah outside
    have ih := inside ah
    have d : ∃ p : S, (windowBoxSize S a L δ m h).factorization p.val+K < a i p := by
      cases h with
      | inl c => exact cover.smallDeficient i c ih
      | inr j =>
        have ne : i ≠ j.1 := by
          intro eq
          apply outside
          refine ⟨j.2,?_⟩
          change Sum.inr (i,j.2) = Sum.inr j
          rw [eq]
        have mem : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) :=
          inr_mem_disjSum.mp ih
        exact cover.nearDeficient i j.1 j.2 ne (mem_filter.mp mem).2
    obtain ⟨p,hp⟩ := d
    refine ⟨p,?_⟩
    have bc := cost p
    omega

end ArticleI.Manuscript
