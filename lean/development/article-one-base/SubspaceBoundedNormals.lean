import EvertseDescentPlaces
import EvertseLines
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! From a bound for one hyperplane normal at a large primitive point
to the finite family of proper subspaces used by Evertse. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical

/-- The selected product scales by the outside prime part of the
integral rescaling factor, once for each form at each place. -/
theorem formsProductIntegralScale {n : ℕ} (S : Alphabet) (hs : PrimeSet S)
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (g : ℕ) (gp : 0 < g) (z : Fin n → ℤ) :
    rationalFormsProduct S a b (fun i => (g:ℤ)*z i) =
      (outsideBandMass S g : ℝ)^n * rationalFormsProduct S a b z := by
  let forms (v : SelectedPlace S) : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    match v with | none => a | some p => b p
  have asProduct (x : Fin n → ℤ) :
      rationalFormsProduct S a b x =
        ∏ v : SelectedPlace S, ∏ i : Fin n, placeValue v (forms v (fun j => (x j : ℚ)) i) := by
    rw [Fintype.prod_option]
    rfl
  have coeff : (fun i : Fin n => (((g:ℤ)*z i : ℤ) : ℚ)) =
      (g : ℚ) • (fun j => (z j : ℚ)) := by
    funext i
    simp
  rw [asProduct,asProduct,coeff]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,placeValue_mul hs,prod_mul_distrib,
    prod_const,Finset.card_univ,Fintype.card_fin]
  rw [prod_pow,Fintype.prod_option]
  have factor : placeValue (none : SelectedPlace S) (g : ℚ) *
      (∏ p : S, placeValue (some p) (g : ℚ)) = (outsideBandMass S g : ℝ) := by
    simpa [placeValue,abs_of_nonneg (show (0:ℝ) ≤ g by positivity)] using
      coordinateOutsideMass S hs (z := (g:ℤ)) (by exact_mod_cast gp.ne')
  rw [factor]

private noncomputable def normalForm {n : ℕ} (y : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, (y i : ℚ)*x i
  map_add' x z := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm (↑(y _):ℚ) c,mul_sum]

private theorem normalKernel_proper {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) :
    (normalForm y).ker ≠ ⊤ := by
  classical
  by_contra eq
  apply hy
  funext i
  let e (j : Fin n) : ℚ := if j = i then 1 else 0
  have inside : e ∈ (normalForm y).ker := eq ▸ Submodule.mem_top
  change (∑ j, (y j : ℚ)*e j) = 0 at inside
  rw [Finset.sum_eq_single i] at inside
  · simpa [e] using inside
  · intro j _ ne
    simp [e,ne]
  · simp

private noncomputable def integerCube (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N:ℤ)) (N:ℤ)

private theorem inIntegerCube {n N : ℕ} {x : Fin n → ℤ} (h : minimalTupleHeight x ≤ N) :
    x ∈ integerCube n N := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (x i).natAbs ≤ N :=
    (le_sup (s := univ) (f := fun j => (x j).natAbs) (mem_univ i)).trans h
  have a : |x i| ≤ (N:ℤ) := by rwa [← Int.natCast_natAbs,Int.ofNat_le]
  exact mem_Icc.mpr (abs_le.mp a)

/-- Bounded integer normal vectors give finitely many proper kernels.
This applies to a large-primitive-point theorem with any fixed height
cutoff and normal bound. Small primitive points give proper lines.
Vectors with a zero coordinate give coordinate hyperplanes. -/
theorem subspaceCoverOfBoundedPrimitiveNormals {n : ℕ} (hn : 2 ≤ n)
    (S : Alphabet) (hs : PrimeSet S)
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (ε : ℝ) (ep : 0 < ε) (threshold normalBound : ℕ)
    (findNormal : ∀ z : Fin n → ℤ, (∀ i, z i ≠ 0) →
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) →
      threshold < minimalTupleHeight z →
      rationalFormsProduct S a b z < (minimalTupleHeight z : ℝ)^(-ε) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ minimalTupleHeight y ≤ normalBound ∧
        ∑ i, y i*z i = 0) :
    ∃ (W : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ U ∈ W, U ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        rationalFormsProduct S a b x < (minimalTupleHeight x : ℝ)^(-ε) →
        ∃ U ∈ W, (fun i => (x i : ℚ)) ∈ U := by
  classical
  let kernel (y : Fin n → ℤ) := (normalForm y).ker
  let line (z : Fin n → ℤ) := Submodule.span ℚ {(fun i => (z i : ℚ))}
  let coordinate (i : Fin n) := (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i).ker
  let normals := ((integerCube n normalBound).filter fun y => y ≠ 0).image kernel
  let small := (integerCube n threshold).image line
  let zeros := (univ : Finset (Fin n)).image coordinate
  refine ⟨normals ∪ small ∪ zeros,?_,?_⟩
  · intro U hU
    rcases mem_union.mp hU with hU|hU
    · rcases mem_union.mp hU with hU|hU
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hU
        exact normalKernel_proper (mem_filter.mp hy).2
      · obtain ⟨z,_,rfl⟩ := mem_image.mp hU
        have dim : Module.finrank ℚ (line z) ≤ 1 := by
          let w (i : Fin n) : ℚ := z i
          change Module.finrank ℚ (Submodule.span ℚ {w}) ≤ 1
          by_cases eq : w = 0
          · rw [eq,Submodule.span_zero_singleton]
            simp
          · rw [finrank_span_singleton eq]
        have lt : Module.finrank ℚ (line z) < Module.finrank ℚ (Fin n → ℚ) := by
          rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
          omega
        exact (Submodule.lt_top_of_finrank_lt_finrank lt).ne
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hU
      intro eq
      have inside : (fun _ : Fin n => (1:ℚ)) ∈ coordinate i := eq ▸ Submodule.mem_top
      change (1:ℚ) = 0 at inside
      exact one_ne_zero inside
  · intro x _ inequality
    by_cases nonzero : ∀ i, x i ≠ 0
    · have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
      obtain ⟨g,z,gp,read,zn,primitive,_⟩ := primitiveMinimalTuple x nonzero
      have castRead : (fun i => (x i : ℚ)) = (g : ℚ) • (fun i => (z i : ℚ)) := by
        funext i
        simp [read]
      have hPos : 0 < minimalTupleHeight z := by
        exact (Int.natAbs_pos.mpr (zn ⟨0,by omega⟩)).trans_le
          (le_sup (s := univ) (f := fun i => (z i).natAbs) (mem_univ _))
      have lower : minimalTupleHeight z ≤ minimalTupleHeight x := by
        unfold minimalTupleHeight
        apply Finset.sup_le
        intro i _
        apply (Nat.le_mul_of_pos_left _ gp).trans
        have eq := congrArg Int.natAbs (read i)
        rw [Int.natAbs_mul,Int.natAbs_natCast] at eq
        rw [← eq]
        exact le_sup (f := fun j => (x j).natAbs) (mem_univ i)
      have normed :
          rationalFormsProduct S a b z < (minimalTupleHeight z : ℝ)^(-ε) := by
        have pos : 0 ≤ rationalFormsProduct S a b z :=
          mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
            (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by exact_mod_cast padicNorm.nonneg _)
        have factor : (1:ℝ) ≤ (outsideBandMass S g : ℝ)^n := by
          apply one_le_pow₀
          exact_mod_cast (outsideBandMass_pos S g)
        have readx : x = fun i => (g:ℤ)*z i := funext read
        have scale : rationalFormsProduct S a b x =
            (outsideBandMass S g : ℝ)^n * rationalFormsProduct S a b z :=
          (congrArg (rationalFormsProduct S a b) readx).trans (formsProductIntegralScale S hs a b g gp z)
        rw [scale] at inequality
        exact (le_mul_of_one_le_left pos factor).trans_lt <| inequality.trans_le <|
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hPos) (by exact_mod_cast lower) (by linarith)
      by_cases large : threshold < minimalTupleHeight z
      · obtain ⟨y,yn,hY,prodZ⟩ := findNormal z zn primitive large normed
        have mem : kernel y ∈ normals :=
          mem_image.mpr ⟨y,mem_filter.mpr ⟨inIntegerCube hY,yn⟩,rfl⟩
        refine ⟨kernel y,mem_union.mpr (Or.inl (mem_union.mpr (Or.inl mem))),?_⟩
        rw [castRead]
        apply Submodule.smul_mem
        change (∑ i, (y i : ℚ)*(z i : ℚ)) = 0
        exact_mod_cast prodZ
      · have mem : line z ∈ small := mem_image.mpr ⟨z,inIntegerCube (le_of_not_gt large),rfl⟩
        refine ⟨line z,mem_union.mpr (Or.inl (mem_union.mpr (Or.inr mem))),?_⟩
        rw [castRead]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · push Not at nonzero
      obtain ⟨i,hi⟩ := nonzero
      refine ⟨coordinate i,mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)),?_⟩
      change (x i : ℚ) = 0
      simp [hi]

/-- The large primitive point conclusion obtained by bounding the
projective height of a hyperplane normal over the rationals. -/
def LargePrimitiveHyperplaneBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Alphabet), PrimeSet S →
    ∀ (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
      (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
      (ε : ℝ), 0 < ε →
    ∃ (threshold normalBound : ℕ), ∀ z : Fin n → ℤ, (∀ i, z i ≠ 0) →
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) →
      threshold < minimalTupleHeight z →
      rationalFormsProduct S a b z < (minimalTupleHeight z : ℝ)^(-ε) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ minimalTupleHeight y ≤ normalBound ∧
        ∑ i, y i*z i = 0

/-- Convert the normal-height conclusion to the qualitative rational
subspace theorem used in the arithmetic of A.2. -/
theorem rationalPadicSubspaceOfBoundedPrimitiveNormals (bound : LargePrimitiveHyperplaneBound) :
    RationalPadicSubspaceTheorem := by
  intro n hn S hs a b ε ep
  obtain ⟨threshold,normalBound,findNormal⟩ := bound n hn S hs a b ε ep
  exact subspaceCoverOfBoundedPrimitiveNormals hn S hs a b ε ep threshold normalBound findNormal

end ArticleI.Manuscript
