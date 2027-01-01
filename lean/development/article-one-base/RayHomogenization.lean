import RayOrbitRealization

/-! Homogenization of the inhomogeneous constant ray system. The
additional coordinate is one throughout the prescribed orbit. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- Adjoin a first coordinate carrying the constant series one. -/
noncomputable def homogeneousRayMatrix {J : Type} (A : Matrix J J K) (r : J → K) :
    Matrix (Option J) (Option J) K
  | none, none => 1
  | none, some _ => 0
  | some i, none => r i
  | some i, some j => A i j

@[simp] theorem homogeneousRayMatrix_none {J : Type} [Fintype J] (A : Matrix J J K)
    (r : J → K) (x : Option J → K) :
    (homogeneousRayMatrix A r).mulVec x none = x none := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,homogeneousRayMatrix]

@[simp] theorem homogeneousRayMatrix_some {J : Type} [Fintype J] (A : Matrix J J K)
    (r : J → K) (x : Option J → K) (i : J) :
    (homogeneousRayMatrix A r).mulVec x (some i) =
      r i * x none + A.mulVec (fun j => x (some j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,homogeneousRayMatrix]

/-- Every evaluated augmented matrix is invertible when the original
constant matrix is invertible. No division by a forcing value occurs. -/
theorem homogeneousRayMatrix_bijective {J : Type} [Fintype J] (A : Matrix J J K)
    (unit : Function.Bijective A.mulVec) (r : J → K) :
    Function.Bijective (homogeneousRayMatrix A r).mulVec := by
  constructor
  · intro x y eq
    have read : x none = y none := by simpa using congrFun eq none
    have blocks : A.mulVec (fun j => x (some j)) = A.mulVec (fun j => y (some j)) := by
      funext i
      have h := congrFun eq (some i)
      simpa [read] using h
    have rest := unit.1 blocks
    funext j
    cases j with
    | none => exact read
    | some i => exact congrFun rest i
  · intro y
    obtain ⟨z,read⟩ := unit.2 (fun i => y (some i) - r i * y none)
    let x (i : Option J) := i.elim (y none) z
    refine ⟨x,?_⟩
    funext j
    cases j with
    | none => simp [x]
    | some i =>
      have h := congrFun read i
      simp [x,h,add_sub_cancel] 

/-- The actual values of a ray system satisfy a homogeneous equation
on the full prescribed orbit, with the invertible augmented matrix
built from the rational forcing values at that point. -/
theorem homogeneousRayValuesOnOrbit {J : Type} [Fintype J] {q : ℕ} (hq : 2 ≤ q)
    (x R : J → Series) (A : Matrix J J K) (unit : Function.Bijective A.mulVec)
    (convergesX : ∀ i, Converges (x i)) (rhs : ∀ i, AllowedRHS (R i))
    (equations : ∀ i, x i = R i + ∑ j, A i j • V q (x j))
    (α : K) (inside : InDisc α) :
    ∃ (y : ℕ → J → ℂ) (r : ℕ → J → K),
      (∀ t, Values x (α^(q^t)) (y t)) ∧
      (∀ t i, RegularValue (R i) (α^(q^t)) (r t i)) ∧
      (∀ t, Function.Bijective (homogeneousRayMatrix A (r t)).mulVec) ∧
      ∀ t (i : Option J), i.elim (1 : ℂ) (y t) =
        ∑ j : Option J, embed (homogeneousRayMatrix A (r t) i j) *
          j.elim (1 : ℂ) (y (t+1)) := by
  classical
  obtain ⟨y,values,read⟩ := rayValuesOnOrbit hq x R A convergesX rhs equations α inside
  choose r reg eq using read
  refine ⟨y,r,values,reg,fun t => homogeneousRayMatrix_bijective A unit (r t),?_⟩
  intro t i
  cases i with
  | none => simp [homogeneousRayMatrix,Fintype.sum_option]
  | some i => simpa [homogeneousRayMatrix,Fintype.sum_option] using eq t i

end ArticleI.Manuscript
