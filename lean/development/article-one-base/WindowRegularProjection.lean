import WindowActualProjection
import WindowRegularRestore

/-! A single bounded projector acts on the entire finite sum for a
regular row. Equal conductors retain only the unshifted part. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ : ℝ} {P : WindowBoxTag S G I → Polynomial ℤ}
variable {M f : ℕ} [NeZero M] [NeZero f]

theorem projectRegularRows (hf : f ∣ M) (i : (chosenSeeds f).I)
    (D : ℕ) (k : Fin (D+1)) (gap : ℝ) (gapPos : 0 < gap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ) (u : (ZMod M)ˣ → Fin (D+1) → ℕ), 1 ≤ U →
      (∀ a j, (u a j:ℝ)/U ∈ Set.Icc 1 2) →
      (∀ a j j', j ≠ j' → gap ≤ ‖(u a j:ℝ)/U-(u a j':ℝ)/U‖) →
      (∀ a j, 0 < u a j ∧ u a j ≡ a.val.val [MOD M]) →
      ∃ l : (ZMod M)ˣ → Fin (D+1) → ℂ,
        (∑ a, ∑ j, ‖l a j‖) ≤ C ∧
        ∀ {S : Alphabet} {I : Type} [Fintype I] {G : ℕ}
          (_hs : PrimeSet S) (a : I → S →₀ ℕ) (P : WindowBoxTag S G I → Polynomial ℤ) (L δ : ℝ) (j : I) (B : ℕ),
          let Q (g : ℕ) := GoodNearChoices a j P g B
          let unshifted (g : ℕ) : Q g := ⟨0,fun _ h => (by
            have absurd := (mem_filter.mp h).2
            exact (absurd rfl).elim)⟩
          let value (g : ℕ) [NeZero g] (v : (ZMod g)ˣ → K)
              (k' : Fin (D+1)) (weight : Q g → ℂ) :=
            ∑ r, ∑ s, l r s * ∑ d : Q g, weight d *
              component (periodicSeed g k'.val v) (d.val.multiplier*u r s-d.val.correction (a j) L δ)
          (∀ {g : ℕ} [NeZero g], g ∣ M → ∀ (v : (ZMod g)ˣ → K) (k' : Fin (D+1)) (weight : Q g → ℂ),
            (∀ (d : Q g) r s, d.val.correction (a j) L δ < d.val.multiplier*u r s) →
            value g v k' weight ≠ 0 → f ≤ g) ∧
          ∀ (i' : (chosenSeeds f).I) (k' : Fin (D+1)) (weight : Q f → ℂ),
            (∀ (d : Q f) r s, d.val.correction (a j) L δ < d.val.multiplier*u r s) →
            value f ((chosenSeeds f).v i') k' weight =
              if i' = i ∧ k' = k then weight (unshifted f) else 0 := by
  obtain ⟨C,c0,get⟩ := projectActualPeriodicValues hf i D k gap gapPos
  refine ⟨C,c0,?_⟩
  intro U u big box sep residue
  obtain ⟨l,cost,read,drop⟩ := get U u big box sep residue
  refine ⟨l,cost,?_⟩
  intro T J finite G hs a P L δ j B Q unshifted value
  have split (g : ℕ) [NeZero g] (v : (ZMod g)ˣ → K) (k' : Fin (D+1)) (weight : Q g → ℂ) :
      value g v k' weight =
        ∑ d : Q g, ∑ r, ∑ s, l r s*(weight d *
          component (periodicSeed g k'.val v) (d.val.multiplier*u r s-d.val.correction (a j) L δ)) := by
    dsimp only [value]
    simp_rw [mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (Fin (D+1)))) (t := (univ : Finset (Q g)))]
    exact sum_comm
  constructor
  · intro g _ hg v k' w room nz
    by_contra! h
    apply nz
    rw [split]
    apply sum_eq_zero
    intro d _
    by_contra z
    exact h.not_ge ((drop hg v k' _ _ (w d) (room d) z).1)
  · intro i' k' w room
    have zeroActive : (unshifted f).val.active = ∅ := by
      ext p
      simp [NearChoices.active,unshifted]
    rw [split,sum_eq_single_of_mem (unshifted f) (mem_univ _)]
    · have shiftOne : (unshifted f).val.multiplier = 1 := by rw [NearChoices.multiplier,zeroActive,prod_empty]
      have shiftZero : (unshifted f).val.correction (a j) L δ = 0 := by
        rw [NearChoices.correction,NearChoices.total,zeroActive,sum_empty,mul_zero,Nat.zero_div]
      simp_rw [shiftOne,shiftZero,one_mul,Nat.sub_zero]
      exact read i' k' (w (unshifted f))
    · intro d _ ne
      have nonempty : d.val.active.Nonempty := by
        by_contra empty
        have eq := not_nonempty_iff_eq_empty.mp empty
        apply ne
        apply Subtype.ext
        funext p
        apply Fin.ext
        change (d.val p).val = 0
        by_contra z
        have hit : p ∈ d.val.active := mem_filter.mpr ⟨mem_univ _,z⟩
        exact notMem_empty p (eq ▸ hit)
      obtain ⟨p,hp⟩ := nonempty
      have primeRequired : p.val ∣ f := (d.property p hp).2.1
      have hb : p.val ∣ d.val.multiplier := dvd_prod_of_mem _ hp
      by_contra nz
      have le := (drop hf _ k' _ _ (w d) (room d) nz).2 p.val primeRequired hb
      exact (Nat.div_lt_self (NeZero.pos f) (hs p.val p.property).one_lt).not_ge le

end ArticleI.Manuscript.WindowRawArrays
