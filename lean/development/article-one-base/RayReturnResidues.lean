import RayReturnLattice
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A uniform modulus for the positive and negative integer
combinations of return displacements. The rational coordinate maps
of a fixed return basis supply a common denominator. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

private theorem scaleRationalTable {I J : Type} [Fintype I] [Fintype J] (c : I → J → ℚ) :
    ∃ (m : ℕ) (g : I → J → ℤ), 0 < m ∧ ∀ i j, (g i j : ℚ) = (m : ℚ) * c i j := by
  let m := ∏ ij : I × J, (c ij.1 ij.2).den
  have mp : 0 < m := Finset.prod_pos fun ij _ => (c ij.1 ij.2).pos
  have scaled (i : I) (j : J) : ∃ t : ℤ, (t : ℚ) = (m : ℚ) * c i j := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun ij : I × J => (c ij.1 ij.2).den)
      (Finset.mem_univ (i, j))
    refine ⟨(k : ℤ) * (c i j).num, ?_⟩
    have ne : ((c i j).den : ℚ) ≠ 0 := by exact_mod_cast (c i j).pos.ne'
    change _ = (m : ℚ) * c i j
    calc
      _ = (k : ℚ) * (c i j).num := by push_cast; rfl
      _ = (((c i j).den : ℚ) * k) * ((c i j).num / (c i j).den) := by field_simp
      _ = _ := by rw [← Nat.cast_mul, ← hk, Rat.num_div_den]
  choose g hg using scaled
  exact ⟨m, g, mp, hg⟩

private theorem rationalPi_expand {I : Type} [Fintype I] [DecidableEq I] (x : I → ℚ) :
    (∑ i, x i • Pi.single i (1 : ℚ)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne.symm]
  · simp

/-- Two lattice vectors in a common coordinate residue class have a
difference in the integer span of a fixed finite set of directions. -/
theorem rayReturn_uniformModulus {I : Type} [Fintype I] (R : Set (I → ℕ)) :
    let cast (d : I → ℕ) : I → ℚ := fun i => d i
    let L := Submodule.span ℚ (cast '' R)
    ∃ (J : Type) (_ : Fintype J) (d : J → I → ℕ) (m : ℕ),
      (∀ j, d j ∈ R) ∧ 0 < m ∧
      ∀ v w : I → ℕ, cast v ∈ L → cast w ∈ L → (∀ i, v i % m = w i % m) →
        ∃ c : J → ℤ, ∀ i, (w i : ℤ) - v i = ∑ j, c j * (d j i : ℤ) := by
  classical
  dsimp only
  let cast (d : I → ℕ) : I → ℚ := fun i => d i
  let L := Submodule.span ℚ (cast '' R)
  obtain ⟨f, member, span, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (cast '' R)
  let J := Fin (Module.finrank ℚ L)
  choose d inR hf using member
  let S := Submodule.span ℚ (Set.range f)
  let b : Module.Basis J ℚ S := Module.Basis.span li
  obtain ⟨extend, extend_read⟩ := b.repr.toLinearMap.exists_extend
  let e (i : I) : I → ℚ := Pi.single i 1
  obtain ⟨m, g, mp, gd⟩ := scaleRationalTable (fun (i : I) (j : J) => extend (e i) j)
  refine ⟨J, inferInstance, d, m, inR, mp, fun v w hv hw same => ?_⟩
  let z (i : I) : ℤ := ((w i / m : ℕ) : ℤ) - ((v i / m : ℕ) : ℤ)
  have diffN (i : I) : (w i : ℤ) - v i = (m : ℤ) * z i := by
    have wr : ((w i % m : ℕ) : ℤ) + (m : ℤ) * ((w i / m : ℕ) : ℤ) = w i := by
      exact_mod_cast Nat.mod_add_div (w i) m
    have vr : ((v i % m : ℕ) : ℤ) + (m : ℤ) * ((v i / m : ℕ) : ℤ) = v i := by
      exact_mod_cast Nat.mod_add_div (v i) m
    rw [same i] at vr
    change (w i : ℤ) - v i = (m : ℤ) * (((w i / m : ℕ) : ℤ) - ((v i / m : ℕ) : ℤ))
    linarith
  let x : S := ⟨cast w - cast v, by change cast w - cast v ∈ Submodule.span ℚ (Set.range f); rw [span]; exact L.sub_mem hw hv⟩
  have xEq : (x : I → ℚ) = ∑ i, ((m : ℚ) * (z i : ℚ)) • e i := by
    let cf (i : I) := (m : ℚ) * (z i : ℚ)
    have mapDiff : (x : I → ℚ) = cf := by
      funext i
      change (w i : ℚ) - v i = (m : ℚ) * (z i : ℚ)
      exact_mod_cast diffN i
    rw [rationalPi_expand cf, mapDiff]
  let c (j : J) : ℤ := ∑ i, z i * g i j
  have repr (j : J) : (c j : ℚ) = b.repr x j := by
    have extEq : extend (x : I → ℚ) = b.repr x :=
      LinearMap.congr_fun extend_read x
    rw [← extEq, xEq, map_sum]
    simp only [c, Int.cast_sum, Int.cast_mul, map_smul, Finsupp.finsetSum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, gd]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eval := congrArg (fun v : S => (v : I → ℚ)) (b.sum_repr x)
  have basisVal (j : J) : (b j : I → ℚ) = cast (d j) :=
    (Module.Basis.coe_span_apply li j).trans (hf j).symm
  have read (i : I) : (∑ j, (c j : ℚ) * (d j i : ℚ)) = (w i : ℚ) - v i := by
    have eq := congrFun eval i
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, x, cast, Pi.sub_apply, basisVal, ← repr] using eq
  exact ⟨c, fun i => by exact_mod_cast (read i).symm⟩

/-- Select one piecewise syndetic class of the uniform modulus.
All forward depth differences inside that class are differences of
two nonnegative combinations of the same recurring directions. -/
theorem rayReturn_piecewiseSyndeticResidues {I : Type} [Fintype I] (k : ℕ → I → ℕ) {Z : Set ℕ}
    (large : RayPiecewiseSyndetic Z) (mono : ∀ i, Monotone fun t => k t i)
    (span : ∀ t, (fun i => (k t i : ℚ)) ∈ Submodule.span ℚ
      ((fun d : I → ℕ => fun i => (d i : ℚ)) '' rayReturnDirections k Z)) :
    ∃ (J : Type) (_ : Fintype J) (d : J → I → ℕ) (Z₁ : Set ℕ),
      (∀ j, d j ∈ rayReturnDirections k Z) ∧
      Z₁ ⊆ Z ∧ RayPiecewiseSyndetic Z₁ ∧
      ∀ t ∈ Z₁, ∀ u ∈ Z₁, t ≤ u →
        ∃ posCoef negCoef : J → ℕ, ∀ i,
          (k u i-k t i) + (∑ j, negCoef j * d j i) = ∑ j, posCoef j * d j i := by
  classical
  obtain ⟨J, _, d, m, inR, mp, combination⟩ := rayReturn_uniformModulus (rayReturnDirections k Z)
  let color (t : ℕ) (i : I) : Fin m := ⟨k t i % m, Nat.mod_lt _ mp⟩
  let cell (a : I → Fin m) := {t ∈ Z | color t = a}
  have cover : Z ⊆ ⋃ a ∈ (Finset.univ : Finset (I → Fin m)), cell a := fun t ht =>
    Set.mem_iUnion.mpr ⟨color t, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ht, rfl⟩⟩
  obtain ⟨a, _, many⟩ := RayPiecewiseSyndetic.exists_mem_finset
    (Finset.univ : Finset (I → Fin m)) cell (large.mono cover)
  refine ⟨J, inferInstance, d, cell a, inR, fun _ ht => ht.1, many, ?_⟩
  intro t ht u hu before
  have same (i : I) : k t i % m = k u i % m :=
    congrArg (fun col : I → Fin m => (col i).val) (ht.2.trans hu.2.symm)
  obtain ⟨c, read⟩ := combination (k t) (k u) (span t) (span u) same
  let posCoef (j : J) := (c j).toNat
  let negCoef (j : J) := (-c j).toNat
  have signs (j : J) : (posCoef j : ℤ) - (negCoef j : ℤ) = c j := by
    dsimp [posCoef, negCoef]
    by_cases nonneg : 0 ≤ c j
    · rw [Int.toNat_of_nonneg nonneg, Int.toNat_of_nonpos (neg_nonpos.mpr nonneg)]
      simp
    · rw [Int.toNat_of_nonpos (by omega : c j ≤ 0), Int.toNat_of_nonneg (by omega : 0 ≤ -c j)]
      simp
  refine ⟨posCoef, negCoef, fun i => ?_⟩
  have cast : ((k u i-k t i : ℕ) : ℤ) = (k u i : ℤ) - (k t i : ℤ) :=
    Int.ofNat_sub (mono i before)
  have sums : (∑ j, (c j : ℤ) * (d j i : ℤ)) =
      (∑ j, (posCoef j : ℤ) * (d j i : ℤ)) - (∑ j, (negCoef j : ℤ) * (d j i : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul, signs]
  exact_mod_cast (show ((k u i-k t i : ℕ) : ℤ) + ∑ j, (negCoef j : ℤ) * (d j i : ℤ) =
      ∑ j, (posCoef j : ℤ) * (d j i : ℤ) by rw [cast, read, sums, sub_add_cancel])

end ArticleI.Manuscript
