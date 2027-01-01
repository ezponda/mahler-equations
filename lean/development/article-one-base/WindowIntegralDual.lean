import WindowIntegralProjection
import PrimitiveReduction

/-! Move the conductor test from primitive character coordinates to
the integral seed coordinates of the actual atoms. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Submodule DirichletCharacter

variable {M f : ℕ} [NeZero M] [NeZero f]

/-- At the full conductor, a fixed linear combination of primitive
character tests recovers a designated integral column at level f.
The coefficients are independent of radius and of the interpolation
points. -/
theorem integralColumnDual (hf : f ∣ M) (i : (chosenSeeds f).I) :
    ∃ (F : Type) (_ : Fintype F) (χ : F → DirichletCharacter K f) (z : F → ℂ),
      (∀ a, (χ a).IsPrimitive) ∧
      ∀ j : (chosenSeeds f).I,
        ∑ a, (∑ b : F, z b*dualWeight (changeLevel hf (χ b)) a) *
          embed ((chosenSeeds f).v j (ZMod.unitsMap hf a)) = if j = i then 1 else 0 := by
  let v := (chosenSeeds f).v
  have iv : LinearIndependent K v := by
    exact (chosenSeeds f).good 0 |>.1.of_comp (periodicSeed f 0)
  let W := span K (Set.range v)
  obtain ⟨Q,hQ⟩ := W.exists_isCompl
  let coord : ((ZMod f)ˣ → K) →ₗ[K] K :=
    (Finsupp.lapply i).comp (iv.repr.comp (W.projectionOnto Q hQ))
  have read (j : (chosenSeeds f).I) : coord (v j) = if j = i then 1 else 0 := by
    let x : W := ⟨v j,subset_span (Set.mem_range_self j)⟩
    change (iv.repr (W.projectionOnto Q hQ (v j))) i = _
    rw [show W.projectionOnto Q hQ (v j) = x from W.projectionOnto_apply_left hQ x,
      iv.repr_eq_single j x rfl,Finsupp.single_apply]
  let : NeZero (Monoid.exponent (ZMod f)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let := enoughK (Monoid.exponent (ZMod f)ˣ)
  let F := {χ : DirichletCharacter K f // χ.IsPrimitive}
  let T (a : F) (j : (ZMod M)ˣ) : K := (changeLevel hf a.val j)⁻¹
  let m := (Fintype.card (ZMod M)ˣ : K)
  have mnz : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let z (a : F) : K := m⁻¹*coord (fun j => a.val j)
  let q (j : (ZMod M)ˣ) : K := ∑ b : F, z b*T b j
  have orth (x y : F) : ∑ j : (ZMod M)ˣ, T x j * y.val (ZMod.unitsMap hf j) =
      if x = y then m else 0 := by
    apply embed.injective
    simp only [map_sum,map_mul,T,map_inv₀]
    have eq (j : (ZMod M)ˣ) : y.val (ZMod.unitsMap hf j) = changeLevel hf y.val j :=
      (changeLevel_eq_cast_of_dvd _ hf _).symm
    simp_rw [eq]
    change (∑ j : (ZMod M)ˣ, dualWeight (changeLevel hf x.val) j *
      embed (changeLevel hf y.val j)) = _
    rw [dualCharacter]
    by_cases h : x = y
    · simp [h,m]
    · have diff : changeLevel hf x.val ≠ changeLevel hf y.val :=
        fun z => h (Subtype.ext (changeLevel_injective hf z))
      simp [h,diff]
  have eval (g : (ZMod f)ˣ → K) (hg : g ∈ span K (primitiveColumns f)) :
      ∑ a : (ZMod M)ˣ, q a*g (ZMod.unitsMap hf a) = coord g := by
    induction hg using Submodule.span_induction with
    | mem g hm =>
      obtain ⟨ψ,hψ,rfl⟩ := hm
      let y : F := ⟨ψ,hψ⟩
      change ∑ a : (ZMod M)ˣ, (∑ b : F, z b*T b a)*y.val (ZMod.unitsMap hf a) =
        coord (fun a : (ZMod f)ˣ => y.val a)
      simp_rw [sum_mul,mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum,orth,mul_ite,mul_zero]
      rw [sum_ite_eq']
      simp only [mem_univ,if_true]
      change m⁻¹ * coord (fun j => y.val j) * m = _
      rw [show m⁻¹ * coord (fun j => y.val j) * m = (m⁻¹*m)*coord (fun j => y.val j) by ring,
        inv_mul_cancel₀ mnz,one_mul]
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,sum_add_distrib,map_add,hx,hy]
    | smul c g _ hg =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (q _),← mul_sum,hg,map_smul]
  refine ⟨F,inferInstance,Subtype.val,(fun b => embed (z b)),Subtype.property,?_⟩
  intro j
  have belongs : v j ∈ span K (primitiveColumns f) := by
    rw [primitiveFibreSpace]
    exact ((chosenSeeds f).integral j).1
  have projected := congrArg embed (eval (v j) belongs)
  rw [read j] at projected
  by_cases hj : j = i <;>
    simpa [q,T,map_sum,map_mul,dualWeight,map_inv₀,hj,v] using projected

end ArticleI.Manuscript
