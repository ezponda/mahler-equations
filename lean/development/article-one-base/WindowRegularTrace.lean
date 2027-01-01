import WindowRegularRestore

/-! Read a single bounded shift vector from a nonzero regular word.
Equal numerical box sizes cannot identify their prime-position labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

/-- The shift reconstructed from a retained word is the same finite
parameter used in multiplier interpolation. Both indices and the
normalized signed weight are recovered. -/
theorem traceRegularWord
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (j : I) (i : MixedCopy m)
    (v : SlotWord (e := e) (N := N) (P := P) (H := windowBoxSize S a L δ mesh)
      (taggedSlotSpec (G := G) a δ mesh u regular) j i)
    (NP B : ℕ) (boxCap : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (hj : j ∈ regular) (up : 0 < u j)
    (sm : (copyDilation (mixedLabel m i) v.val.1).primeFactors ⊆ S)
    (cs : (copySeed (mixedLabel m i) v.val.1).conductor.primeFactors ⊆ S)
    (budget : ∀ p : S, (copySeed (mixedLabel m i) v.val.1).conductor.factorization p.val+NP ≤ K₀)
    (coprime : ∀ p : S, ¬ p.val ∣ u j)
    (crt : ∀ (p : S) k, k ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P k).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh k
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (sieve : ∀ (A : Finset (WindowBoxTag S G I)) (d : WindowBoxTag S G I → ℕ), (∀ k, d k ≤ B) →
      let s₀ := copyDilation (mixedLabel m i) v.val.1
      ⌊L^δ⌋₊ < (copySeed (mixedLabel m i) v.val.1).conductor * (s₀/s₀.gcd (index S (a j))) →
      j ∈ regular →
      ¬ u j*index S (a j) ≡ (∑ k ∈ A, d k * windowBoxSize S a L δ mesh k) [MOD s₀])
    (constant : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).coeff 0 ≠ 0) :
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    ∃ d : NearChoices S B, d.good P a j (copySeed (mixedLabel m i) v.val.1).conductor ∧
      copyDilation (mixedLabel m i) v.val.1 = index S (a j)/d.multiplier ∧
      v.val.2.1.val = d.multiplier*u j-d.correction (a j) L δ ∧
      (∀ q : windowBoxPositions S G a δ mesh,
        (v.val.2.2 q).val = nearDegree j (fun p => (d p).val) q.val) ∧
      v.weight s =
        copyScalar (mixedLabel m i) v.val.1 *
          PowerSeries.coeff (d.multiplier*u j-d.correction (a j) L δ)
            (copySeed (mixedLabel m i) v.val.1).series *
          d.weights P j := by
  intro s
  let positions := windowBoxPositions S G a δ mesh
  let E := extendFilter a δ mesh (fun q => (v.val.2.2 q).val)
  obtain ⟨T,eq,present,dil,index⟩ :=
    geometricRegularSlot_read hs cover u regular j i v NP B boxCap nCap hj up sm cs budget coprime crt sieve
  let near := windowNearEmbedding S G j
  have cap (p : S) : E (near p) ≤ B := by
    by_cases h : near p ∈ positions
    · rw [show E (near p) = (v.val.2.2 ⟨near p,h⟩).val from
        extendFilter_on a δ mesh _ ⟨near p,h⟩]
      exact (Nat.le_of_lt_succ (v.val.2.2 ⟨near p,h⟩).isLt).trans (boxCap _ h)
    · simp [E,extendFilter,show near p ∉ windowBoxPositions S G a δ mesh from h]
  let d : NearChoices S B := fun p => ⟨E (near p),Nat.lt_succ_of_le (cap p)⟩
  have act : d.active = T := by
    ext p
    have inImage : near p ∈ T.map near ↔ p ∈ T := by
      constructor
      · intro hp
        obtain ⟨q,hq,h⟩ := mem_map.mp hp
        exact near.injective h ▸ hq
      · exact mem_map_of_mem near
    rw [← inImage,eq]
    constructor
    · intro hd
      have nz : E (near p) ≠ 0 := (mem_filter.mp hd).2
      have pr : near p ∈ positions := by
        by_contra absent
        simp [E,extendFilter,show near p ∉ windowBoxPositions S G a δ mesh from absent] at nz
      exact mem_filter.mpr ⟨pr,nz⟩
    · intro hd
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
  have ok : d.good P a j (copySeed (mixedLabel m i) v.val.1).conductor := by
    intro p hp
    have hpT : p ∈ T := act ▸ hp
    have qpos : near p ∈ positions := (mem_filter.mp (eq ▸ mem_map_of_mem near hpT)).1
    have he : (d p).val = (v.val.2.2 ⟨near p,qpos⟩).val := extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨near p,qpos⟩
    exact ⟨(present p hpT).1,(present p hpT).2,by rw [he]; exact v.property.filter ⟨near p,qpos⟩⟩
  have shift (q : positions) : (v.val.2.2 q).val = nearDegree j (fun p => (d p).val) q.val := by
    by_cases h : s.near j q
    · obtain ⟨p,hp⟩ := h
      calc
        _ = E q.val := (extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) q).symm
        _ = E (near p) := congrArg E hp
        _ = nearDegree j (fun p => (d p).val) (near p) := (nearDegree_on (G := G) j (fun p => (d p).val) p).symm
        _ = _ := congrArg (nearDegree j (fun p => (d p).val)) hp.symm
    · exact (v.property.off q h).trans (nearDegree_eq_zero_of_not_owned j _ q.val h).symm
  have index' : v.val.2.1.val = d.multiplier*u j-d.correction (a j) L δ := by
    unfold NearChoices.correction NearChoices.multiplier NearChoices.total
    rw [act]
    exact index
  refine ⟨d,ok,by rw [NearChoices.multiplier,act]; exact dil,index',shift,?_⟩
  have pres (p : S) (hp : (d p).val ≠ 0) := (ok p (mem_filter.mpr ⟨mem_univ _,hp⟩)).1
  unfold SlotWord.weight
  simp_rw [index',shift]
  rw [nearDegree_prod j _ pres constant]
  rfl

end ArticleI.Manuscript.WindowRawArrays
