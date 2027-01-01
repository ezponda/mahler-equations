import WindowIntegralRecovery
import GridEndpoint

/-! Conductors of the actual periodic Taylor values after sampling.
The weights are chosen once per output column and used on every
shift, including shifts whose arguments can be nonunits. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial

private theorem residueAtLowerLevel {M g : ℕ} [NeZero M] (hg : g ∣ M)
    (a : (ZMod M)ˣ) (u : ℕ) (hu : u ≡ a.val.val [MOD M]) :
    (u : ZMod g) = (ZMod.unitsMap hg a).val := by
  have within : (u : ZMod M) = a.val := by
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hu).trans (ZMod.natCast_zmod_val _)
  have reduced := congrArg (ZMod.castHom hg (ZMod g)) within
  rw [map_natCast,ZMod.castHom_apply,← ZMod.unitsMap_val] at reduced
  exact reduced

private theorem zeroExtension_unit {g : ℕ} [NeZero g] (a : (ZMod g)ˣ) (v : (ZMod g)ˣ → K) :
    zeroExtension v a.val = v a := by
  rw [zeroExtension,dif_pos a.isUnit]
  congr 1
  apply Units.ext
  exact a.isUnit.unit_spec

private theorem shiftedPeriodicValue {M g : ℕ} [NeZero M] [NeZero g] (hg : g ∣ M)
    (a : (ZMod M)ˣ) (u b c k : ℕ) (hu : u ≡ a.val.val [MOD M]) (room : c < b*u)
    (v : (ZMod g)ˣ → K) (A : ℂ) :
    A * component (periodicSeed g k v) (b*u-c) =
      embed (zeroExtension v ((b:ZMod g)*↑(a.val.val)-(c:ZMod g))) *
        (C A*(C (b:ℂ)*X-C (c:ℂ))^k).eval (u:ℂ) := by
  have cast : ((b*u-c:ℕ):ZMod g) = (b:ZMod g)*↑(a.val.val)-(c:ZMod g) := by
    have eq : (u : ZMod g) = (a.val.val:ZMod g) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.of_dvd hg)
    rw [Nat.cast_sub room.le,Nat.cast_mul,eq]
  have complex : ((b*u-c:ℕ):ℂ) = (b:ℂ)*(u:ℂ)-(c:ℂ) := by
    rw [Nat.cast_sub room.le,Nat.cast_mul]
  simp only [component,periodicCoeff, (Nat.sub_pos_of_lt room).ne',if_false,map_mul,map_pow,map_natCast,
    cast,complex,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_natCast]
  ring

/-- A nonzero projected term bounds its surviving conductor above
the output conductor. A prime from the active shift lowers that
upper bound by the corresponding factor. The unshifted target
column is recovered exactly, with no change of weights. -/
theorem projectActualPeriodicValues {M f : ℕ} [NeZero M] [NeZero f] (hf : f ∣ M)
    (i : (chosenSeeds f).I) (D : ℕ) (k : Fin (D+1)) (δ : ℝ) (δp : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (U : ℝ) (u : (ZMod M)ˣ → Fin (D+1) → ℕ), 1 ≤ U →
      (∀ a j, (u a j:ℝ)/U ∈ Set.Icc 1 2) →
      (∀ a j j', j ≠ j' → δ ≤ ‖(u a j:ℝ)/U-(u a j':ℝ)/U‖) →
      (∀ a j, 0 < u a j ∧ u a j ≡ a.val.val [MOD M]) →
      ∃ l : (ZMod M)ˣ → Fin (D+1) → ℂ,
        (∑ a, ∑ j, ‖l a j‖) ≤ C₀ ∧
        (∀ (i' : (chosenSeeds f).I) (k' : Fin (D+1)) (A : ℂ),
          ∑ a, ∑ j, l a j * (A * component (periodicSeed f k'.val ((chosenSeeds f).v i')) (u a j)) =
            if i' = i ∧ k' = k then A else 0) ∧
        ∀ {g : ℕ} [NeZero g] (_hg : g ∣ M) (v : (ZMod g)ˣ → K) (k' : Fin (D+1))
          (b c : ℕ) (A : ℂ) (_room : ∀ a j, c < b*u a j),
          (∑ a, ∑ j, l a j * (A * component (periodicSeed g k'.val v) (b*u a j-c))) ≠ 0 →
          f ≤ g ∧ ∀ p : ℕ, p ∣ g → p ∣ b → f ≤ g/p := by
  obtain ⟨C₀,nonneg,project⟩ := boundedIntegralColumnRecovery hf i D k δ δp
  refine ⟨C₀,nonneg,?_⟩
  intro U u bound box sep residue
  obtain ⟨l,cost,unshifted,_small,shifted⟩ := project U (fun a j => (u a j:ℝ)) bound box sep
  refine ⟨l,cost,?_,?_⟩
  · intro j k' A
    have eval (a : (ZMod M)ˣ) (b : Fin (D+1)) :
        A * component (periodicSeed f k'.val ((chosenSeeds f).v j)) (u a b) =
        A * embed ((chosenSeeds f).v j (ZMod.unitsMap hf a)) * (u a b:ℂ)^k'.val := by
      simp only [component,periodicCoeff,(residue a b).1.ne',if_false,map_mul,map_pow,map_natCast,
        residueAtLowerLevel hf a _ (residue a b).2,zeroExtension_unit]
      ring
    simp_rw [eval]
    push_cast at unshifted
    exact unshifted j k' A
  · intro g _ hg v k' b c A room nz
    let P : Polynomial ℂ := C A * (C (b:ℂ)*X-C (c:ℂ))^k'.val
    have linear : (C (b:ℂ)*X-C (c:ℂ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (by simp)) (by simp))
    have cap : P.natDegree ≤ D :=
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
        ((Nat.mul_le_mul_left _ linear).trans (by simpa using Nat.le_of_lt_succ k'.isLt)))
    have survives (p : ℕ) (pg : p ∣ g) (pb : p ∣ b) : f ≤ g/p := by
      by_contra! h
      apply nz
      have m := shifted g hg p b pg pb h v (c:ℤ) P cap
      simp only [Int.cast_natCast,Complex.ofReal_natCast] at m
      simpa only [shiftedPeriodicValue hg _ _ _ _ _ (residue _ _).2 (room _ _) v A,P] using m
    exact ⟨by simpa only [Nat.div_one] using survives 1 (one_dvd _) (one_dvd _),survives⟩

end ArticleI.Manuscript
