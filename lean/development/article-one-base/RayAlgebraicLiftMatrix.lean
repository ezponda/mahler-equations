import RayAlgebraicMonomialCoefficients

/-! Regularity of the algebraic lifting matrix, and its identity
specialization, follow from invertibility at the prescribed point. -/
namespace ArticleI.Manuscript

open Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

private noncomputable def rayMatrixGerm {X S : Type} [TopologicalSpace X] (ξ : X)
    (F : X → Matrix S S ℂ) : Matrix S S (Germ (𝓝 ξ) ℂ) := fun i j => Germ.ofFun (fun w => F w i j)

private theorem rayMatrixGerm_mul {X S : Type} [TopologicalSpace X] [Fintype S]
    (ξ : X) (A B : X → Matrix S S ℂ) :
    rayMatrixGerm ξ A * rayMatrixGerm ξ B = rayMatrixGerm ξ (fun y => A y * B y) := by
  let e : (X → ℂ) →+* Germ (𝓝 ξ) ℂ := Germ.coeRingHom _
  let A' : Matrix S S (X → ℂ) := fun i j y => A y i j
  let B' : Matrix S S (X → ℂ) := fun i j y => B y i j
  change A'.map e * B'.map e = _
  rw [← Matrix.map_mul]
  ext i j
  apply congrArg Germ.ofFun
  funext y
  let ev : (X → ℂ) →+* ℂ := Pi.evalRingHom _ y
  change ((A'*B').map ev) i j = _
  rw [Matrix.map_mul]
  rfl

theorem rayAlgebraicLiftMatrix {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
    (ξ : I → ℂ) (N R : (I → ℂ) → Matrix S S ℂ)
    (N₀ R₀ : Matrix S S (rayAlgebraicAnalyticRing ξ))
    (readN : N₀.map (rayAlgebraicGermEmbedding ξ) = rayMatrixGerm ξ N)
    (readR : R₀.map (rayAlgebraicGermEmbedding ξ) = rayMatrixGerm ξ R)
    (same : N ξ = R ξ) (units : ∀ z, IsUnit (R z)) :
    ∃ B : Matrix S S (rayAlgebraicAnalyticRing ξ),
      B.map (rayAlgebraicGermEmbedding ξ) = rayMatrixGerm ξ (fun z => N z * (R z)⁻¹) ∧
      B.map ((rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype) = 1 := by
  let e := rayAlgebraicGermEmbedding ξ
  obtain ⟨r, hr⟩ := rayAlgebraicGermMatrixUnit ξ R R₀ readR (units ξ)
  let rInv : Matrix S S (rayAlgebraicAnalyticRing ξ) := ↑(r⁻¹ : (Matrix S S (rayAlgebraicAnalyticRing ξ))ˣ)
  let inverse (z : I → ℂ) := (R z)⁻¹
  have inv : R₀*rInv = 1 := by rw [← hr]; exact r.val_inv
  have inv' : rInv*R₀ = 1 := by rw [← hr]; exact r.inv_val
  have sameInverse : rInv.map e = rayMatrixGerm ξ inverse := by
    have right : (R₀.map e) * rayMatrixGerm ξ inverse = 1 := by
      rw [readR, rayMatrixGerm_mul]
      ext i j
      have prod (z : I → ℂ) : R z * inverse z = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (units z))
      have entries : (fun z => (R z * inverse z) i j) = fun _ => (1 : Matrix S S ℂ) i j :=
        funext fun z => congrFun (congrFun (prod z) i) j
      change Germ.ofFun (fun z => (R z * inverse z) i j) = (1 : Matrix S S (Germ (𝓝 ξ) ℂ)) i j
      rw [entries]
      by_cases same : i = j <;> simp [Matrix.one_apply, same] <;> rfl
    have left : (rInv.map e)*(R₀.map e) = 1 := by
      rw [← Matrix.map_mul, inv']
      exact e.mapMatrix.map_one
    calc
      _ = (rInv.map e) * 1 := (mul_one _).symm
      _ = _ := by rw [← right, ← mul_assoc, left, one_mul]
  refine ⟨N₀*rInv, ?_, ?_⟩
  · rw [Matrix.map_mul, readN, sameInverse, rayMatrixGerm_mul]
  · have H : (N₀*rInv).map e = rayMatrixGerm ξ (fun z => N z * inverse z) := by
      rw [Matrix.map_mul, readN, sameInverse, rayMatrixGerm_mul]
    ext i j
    have cell := congrFun (congrFun H i) j
    have value := congrArg (rayGermAtPoint ξ) cell
    change _ = (N ξ * inverse ξ) i j at value
    rw [same, show R ξ * inverse ξ = 1 from
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (units ξ))] at value
    exact value

end ArticleI.Manuscript
