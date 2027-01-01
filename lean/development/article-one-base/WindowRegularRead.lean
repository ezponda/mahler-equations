import WindowGeometricWords
import WindowSignedMonomial

/-! A local option satisfying the sieve has a bounded target quotient.
This verifies slot separation for the restored words as well as for
the words read from an isolated summand. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

private theorem natIndexPositive {label : IntegralSeedLabel} {j : ℕ}
    (h : PowerSeries.coeff j label.series ≠ 0) : 0 < j := by
  apply Nat.pos_of_ne_zero
  intro z
  apply h
  rw [z,PowerSeries.coeff_zero_eq_constantCoeff_apply,label.allowed.1]

/-- Read the exact finite near-choice label and both indices from
a nonzero regular slot word. -/
theorem geometricRegularSlot_read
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
      ¬ u j*index S (a j) ≡ (∑ k ∈ A, d k * windowBoxSize S a L δ mesh k) [MOD s₀]) :
    let E := extendFilter a δ mesh (fun q => (v.val.2.2 q).val)
    let active := (windowBoxPositions S G a δ mesh).filter (fun k => E k ≠ 0)
    ∃ T : Finset S,
      T.map (windowNearEmbedding S G j) = active ∧
      (∀ p ∈ T, 0 < a j p ∧ p.val ∣ (copySeed (mixedLabel m i) v.val.1).conductor) ∧
      let b := ∏ p ∈ T, p.val
      let H := ∑ p ∈ T, E (windowNearEmbedding S G j p) * nearWindowBox S (a j) p (windowPadding S L δ)
      copyDilation (mixedLabel m i) v.val.1 = index S (a j)/b ∧
        v.val.2.1.val = b*u j-b*H/index S (a j) := by
  let label := copySeed (mixedLabel m i) v.val.1
  let s₀ := copyDilation (mixedLabel m i) v.val.1
  let t₀ := v.val.2.1.val
  let d₀ := extendFilter a δ mesh (fun k => (v.val.2.2 k).val)
  let A := (windowBoxPositions S G a δ mesh).filter (fun k => d₀ k ≠ 0)
  have read : (∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k) =
      ∑ k : windowBoxPositions S G a δ mesh, (v.val.2.2 k).val * windowBoxSize S a L δ mesh k.val := by
    rw [← sum_extendFilter a δ mesh L]
    apply sum_subset (subset_univ A)
    intro k _ h
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · have z : d₀ k = 0 := by
        by_contra nz
        exact h (mem_filter.mpr ⟨hk,nz⟩)
      simp [z]
    · simp [d₀,extendFilter,hk]
  have bal : u j*index S (a j) = (∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k)+t₀*s₀ := by
    rw [read,add_comm]
    exact v.property.degree.symm
  have sp : 0 < s₀ := copyDilation_pos _ _
  have tp : 0 < t₀ := natIndexPositive v.property.seed
  have hA : A ⊆ windowBoxPositions S G a δ mesh := filter_subset _ _
  have dCap (k : WindowBoxTag S G I) : d₀ k ≤ B := by
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · have eq : d₀ k = (v.val.2.2 ⟨k,hk⟩).val := extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨k,hk⟩
      rw [eq]
      exact (Nat.le_of_lt_succ (v.val.2.2 ⟨k,hk⟩).isLt).trans (boxCap k hk)
    · simp [d₀,extendFilter,hk]
  have exterior := v.property.exterior hj
  have supp (k) (hk : k ∈ A) : d₀ k ∈ (P k).support ∧ d₀ k ≠ 0 := by
    have present := hA hk
    refine ⟨?_,(mem_filter.mp hk).2⟩
    rw [show d₀ k = (v.val.2.2 ⟨k,present⟩).val from extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨k,present⟩]
    exact Polynomial.mem_support_iff.mpr (v.property.filter ⟨k,present⟩)
  obtain ⟨T,eq,present,fits⟩ := cover.regularSlot hs j NP (u j) s₀ t₀ up sp tp
    label v.property.seed sm cs exterior budget coprime A ((card_le_card hA).trans nCap)
    hA d₀ P supp (fun p k hk => crt p k (hA hk)) (fun bad => sieve A d₀ dCap bad hj) bal
  refine ⟨T,eq,present,fits.1,?_⟩
  have display : (∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k) =
      ∑ p ∈ T, d₀ (windowNearEmbedding S G j p) * nearWindowBox S (a j) p (windowPadding S L δ) := by
    rw [← eq,sum_map]
    rfl
  simpa only [display] using fits.2

end ArticleI.Manuscript.WindowRawArrays
