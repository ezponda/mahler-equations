import RayOrbit
import Exact.Family
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Invertible constant matrices for the scalar ray equations used in A.2. -/
namespace ArticleI.Manuscript

open Finset Polynomial
open scoped Classical

noncomputable section

private def companionEntries {n : ℕ} (a : Fin (n+1) → K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun i j => Fin.cases (a j) (fun k => if j = k.castSucc then 1 else 0) i

private theorem companionEntries_action {M : Type} [AddCommGroup M] [Module K M]
    {n : ℕ} (a : Fin (n+1) → K) (nz : a (Fin.last n) ≠ 0)
    (v : Fin (n+1) → M) (i : Fin (n+1)) :
    (∑ j, companionEntries a i j • v j) = rayCompanion a nz v i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · change (∑ j, (if j = k.castSucc then (1:K) else 0) • v j) = v k.castSucc
    rw [sum_eq_single k.castSucc]
    · simp
    · intro j _ ne
      simp [ne]
    · simp

private theorem companionEntries_invertible {n : ℕ} (a : Fin (n+1) → K)
    (nz : a (Fin.last n) ≠ 0) : IsUnit (companionEntries a) := by
  apply Matrix.isUnit_toLin'_iff.mp
  rw [Module.End.isUnit_iff]
  have eq : (companionEntries a).toLin' =
      (rayCompanion a nz : (Fin (n+1) → K) ≃ₗ[K] (Fin (n+1) → K)).toLinearMap := by
    apply LinearMap.ext
    intro v
    funext i
    rw [Matrix.toLin'_apply]
    exact companionEntries_action a nz v i
  rw [eq]
  exact (rayCompanion a nz).bijective

/-- An independent class forces positive degree in its normalized ray
equation. The resulting constant matrix is invertible over K. The
first coordinate is the original series, and each inhomogeneous
coordinate has a cyclotomic denominator regular at zero. -/
theorem rayBlockConstantMatrix {q : ℕ} (hq : q ≠ 0) {u : Series}
    (hu : cl u ≠ 0) (block : Roots.Block q u) :
    ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) K),
      IsUnit A ∧ ∃ R : Fin (n+1) → Series,
        (∀ i, AllowedRHS (R i)) ∧
        ∀ i : Fin (n+1),
          V (q ^ i.val) u = R i + ∑ j : Fin (n+1), A i j • V q (V (q^j.val) u) := by
  obtain ⟨D, unit, rhs⟩ := block
  have pos : 0 < D.natDegree := by
    by_contra! h
    have d0 : D = 1 := by
      have eq := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr (show D.natDegree = 0 by omega)
      simpa [unit] using eq
    rw [d0] at rhs
    have support : (1 : Polynomial K).support = {0} := by
      simpa only [map_one] using (support_C (one_ne_zero : (1:K) ≠ 0))
    have allowed : AllowedRHS u := by simpa [support, Vone] using rhs
    apply hu
    apply (Submodule.Quotient.mk_eq_zero rational).mpr
    obtain ⟨N, E, repr, _⟩ := allowed.2
    exact ⟨N,E,repr⟩
  let R : Series := ∑ i ∈ D.support, D.coeff i • V (q^i) u
  let n := D.natDegree-1
  have degree : D.natDegree = n+1 := by dsimp [n]; omega
  let a : Fin (n+1) → K := fun i => -D.coeff (i.val+1)
  obtain ⟨nz, eq⟩ := rayCompanionSystem q n hq u D unit degree R rfl
  change a (Fin.last n) ≠ 0 at nz
  let r : Fin (n+1) → Series := Fin.cases R (fun _ => 0)
  refine ⟨n,companionEntries a,companionEntries_invertible a nz,r,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact rhs
    · change AllowedRHS (0 : Series)
      exact ⟨by simp,0,1,by simp [Represents],by simp [Cyclotomic]⟩
  · intro i
    rw [companionEntries_action a nz]
    exact congrFun eq i

/-- The actual scalar rays embed as selected coordinates of one
regular constant-matrix companion system. The dependent sum accommodates
different denominator degrees and an empty input family. -/
theorem rayFamilyConstantMatrix {I : Type} [Fintype I] {q : ℕ} (hq : q ≠ 0)
    {g : I → Series} (ind : LinearIndependent K (cl ∘ g))
    (block : ∀ i, Roots.Block q (g i)) :
    ∃ (n : I → ℕ) (A : Matrix (Σ i, Fin (n i+1)) (Σ i, Fin (n i+1)) K),
      Function.Bijective A.mulVec ∧ ∃ R : (Σ i, Fin (n i+1)) → Series,
        (∀ i, AllowedRHS (R i)) ∧
        ∀ i : (Σ i, Fin (n i+1)),
          V (q ^ i.2.val) (g i.1) = R i +
            ∑ j : (Σ i, Fin (n i+1)), A i j • V q (V (q^j.2.val) (g j.1)) := by
  classical
  choose n A unit R rhs eq using fun i => rayBlockConstantMatrix hq (ind.ne_zero i) (block i)
  let M := Matrix.blockDiagonal' A
  refine ⟨n,M,?_,fun i => R i.1 i.2,fun i => rhs i.1 i.2,?_⟩
  · have familyUnit : IsUnit A := by
      choose U hU using unit
      refine ⟨⟨A,fun i => ↑((U i)⁻¹),?_,?_⟩,rfl⟩
      · funext i
        change A i * (((U i)⁻¹).val) = 1
        rw [← hU i,Units.mul_inv]
      · funext i
        change (((U i)⁻¹).val) * A i = 1
        rw [← hU i,Units.inv_mul]
    have matrixUnit : IsUnit M :=
      familyUnit.map (Matrix.blockDiagonal'RingHom (fun i => Fin (n i+1)) K)
    have linearUnit := Matrix.isUnit_toLin'_iff.mpr matrixUnit
    rw [Module.End.isUnit_iff] at linearUnit
    have act : (M.toLin' : (_ → K) → (_ → K)) = M.mulVec :=
      funext (Matrix.toLin'_apply M)
    exact act ▸ linearUnit
  · rintro ⟨i,k⟩
    rw [eq i k]
    congr 1
    rw [← Finset.univ_sigma_univ,Finset.sum_sigma]
    symm
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro j _
      simp [M,Matrix.blockDiagonal'_apply_eq]
    · intro l _ ne
      apply Finset.sum_eq_zero
      intro j _
      simp [M,Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ne)]
    · simp

/-- Data for a regular one-base block. The finite coordinate type
contains every original series at shift zero. -/
structure RegularRaySystem {I : Type} [Fintype I] (q : ℕ) (g : I → Series) where
  degree : I → ℕ
  matrix : Matrix (Σ i, Fin (degree i+1)) (Σ i, Fin (degree i+1)) K
  invertible : Function.Bijective matrix.mulVec
  forcing : (Σ i, Fin (degree i+1)) → Series
  allowed : ∀ i, AllowedRHS (forcing i)
  seriesEquation : ∀ i : (Σ i, Fin (degree i+1)),
    V (q ^ i.2.val) (g i.1) = forcing i +
      ∑ j : (Σ i, Fin (degree i+1)), matrix i j • V q (V (q^j.2.val) (g j.1))
  absolutelyConvergent : ∀ i : (Σ i, Fin (degree i+1)), Converges (V (q^i.2.val) (g i.1))
  rationalSeries : ∀ i : (Σ i, Fin (degree i+1)), rationalCoefficients (V (q^i.2.val) (g i.1))

/-- The finite systems are constructed on the given blocks, with no
auxiliary specialization hypothesis. -/
theorem regularRaySystem {I : Type} [Fintype I] {q : ℕ} (hq : 2 ≤ q)
    {T : Alphabet} {g : I → Series}
    (sol : ∀ i, SolutionOn T (g i)) (rat : ∀ i, rationalCoefficients (g i))
    (ind : LinearIndependent K (cl ∘ g)) (block : ∀ i, Roots.Block q (g i)) :
    Nonempty (RegularRaySystem q g) := by
  obtain ⟨n,A,unit,R,rhs,equation⟩ := rayFamilyConstantMatrix (by omega) ind block
  refine ⟨⟨n,A,unit,R,rhs,equation,?_,?_⟩⟩
  · intro j
    have hs := (sol j.1).1
    have hg := (familyIff hs _).mpr (sol j.1)
    have d := dilationFamily hs (pow_pos (show 0 < q by omega) j.2.val) hg
    exact converges ((familyIff hs _).mp d)
  · intro j k
    change ∃ r : ℚ, PowerSeries.coeff k (V (q^j.2.val) (g j.1)) = algebraMap ℚ K r
    rw [V,PowerSeries.coeff_mk]
    split
    · exact rat j.1 _
    · exact ⟨0,(map_zero _).symm⟩

/-- The one-variable, normalized rational-forcing form of single-base
constant-matrix specialization. The selected family is independent
modulo the rational series. Its values are given by convergent sums. -/
def ConstantRaySpecialization : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (I J : Type) [Fintype I] [Fintype J]
    (x : J → Series) (pick : I ↪ J) (A : Matrix J J K) (R : J → Series),
    Function.Bijective A.mulVec → (∀ j, Converges (x j)) → (∀ j, rationalCoefficients (x j)) →
    (∀ j, AllowedRHS (R j)) →
    (∀ i, x i = R i + ∑ j, A i j • V q (x j)) →
    LinearIndependent K (cl ∘ x ∘ pick) →
    ∀ (α : K), InDisc α → ∀ z, Values (x ∘ pick) α z → AlgebraicIndependent ℚ z

/-- Convert constant-matrix specialization to the actual same-base
subproblem of A.2. -/
theorem singleOfConstantRaySpecialization (specialize : ConstantRaySpecialization) :
    Roots.Single := by
  intro T b hb q hq _ I _ g sol rat block _ ind z vals
  obtain ⟨sys⟩ := regularRaySystem hq.1 sol rat ind block
  let J := (Σ i, Fin (sys.degree i+1))
  let x : J → Series := fun j => V (q^j.2.val) (g j.1)
  let pick : I ↪ J := ⟨fun i => ⟨i,0⟩,fun _ _ h => congrArg Sigma.fst h⟩
  have selected : x ∘ pick = g := by
    funext i
    change V (q^0) (g i) = g i
    simp [Vone]
  apply specialize q hq.1 I J x pick sys.matrix sys.forcing sys.invertible
    sys.absolutelyConvergent sys.rationalSeries sys.allowed sys.seriesEquation
  · simpa only [Function.comp_assoc,selected] using ind
  · exact reciprocalDisc hb
  · rwa [selected]

/-- Purity at a common point for the selected coordinates of regular
systems at pairwise multiplicatively independent bases. Equal bases
are already grouped in a single system. -/
def ConstantRayPurity : Prop :=
  ∀ (I : Type) [Fintype I] (q : I → ℕ) (g : I → Series),
    (∀ i, 2 ≤ q i) →
    (∀ (i j : I) (m n : ℕ), 0 < m → 0 < n → q i ^ m = q j ^ n → q i = q j) →
    (∀ r ∈ Set.range q, Nonempty (RegularRaySystem r (fun i : {i // q i = r} => g i))) →
    ∀ (α : K), InDisc α → ∀ z, Values g α z →
      (∀ r ∈ Set.range q, AlgebraicIndependent ℚ (fun i : {i // q i = r} => z i)) →
      AlgebraicIndependent ℚ z

/-- Each fibre is promoted to its regular system before using the
external assertion joining the values of the distinct systems. -/
theorem pureOfConstantRayPurity (purity : ConstantRayPurity) : Roots.Pure := by
  intro T b hb I _ g q sol rat prim block indep _ lin z vals groups
  apply purity I q g (fun i => (prim i).1) indep _ _ (reciprocalDisc hb) z vals groups
  rintro r ⟨j,rfl⟩
  apply regularRaySystem (g := fun i : {i // q i = q j} => g i) (prim j).1
    (fun i => sol i) (fun i => rat i) (lin.comp Subtype.val Subtype.val_injective)
  intro i
  exact Eq.mp (congrArg (fun base => Roots.Block base (g i.val)) i.property) (block i.val)

end

end ArticleI.Manuscript
