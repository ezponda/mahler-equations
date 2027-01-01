import RayCertifiedNormalization
import RayWeightInverse

/-! Restore the block support at every point by restricting the
analytic representative to the weight-preserving entries. This
restriction agrees with the germ and its anchor value. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayCertifiedWeightBranch {X S W A : Type} [TopologicalSpace X] [Fintype S]
    [CommRing A] (x₀ : X) (w : S → W) (Ψ : X → Matrix S S ℂ)
    (ev : ℕ → A →+* ℂ) (B : ℕ → Matrix S S ℂ)
    (wt : ∀ t, RayWeightPreserving w (B t)) (Z : Set ℕ)
    (φ : A →+* Germ (𝓝 x₀) ℂ)
    (transport : ∀ Q ∈ orbitRelationIdeal ev (fun t (uv : S × S) => B t uv.1 uv.2) Z,
      eval₂Hom φ (fun (uv : S × S) => Germ.ofFun (fun x => Ψ x uv.1 uv.2)) Q = 0) :
    ∃ Ψ' : X → Matrix S S ℂ,
      (∀ x, RayWeightPreserving w (Ψ' x)) ∧ Ψ =ᶠ[𝓝 x₀] Ψ' ∧ Ψ x₀ = Ψ' x₀ := by
  classical
  let Ψ' (x : X) : Matrix S S ℂ := fun i j => if w i = w j then Ψ x i j else 0
  have off (i j : S) (ne : w i ≠ w j) : ∀ᶠ x in 𝓝 x₀, Ψ x i j = 0 := by
    have mem : MvPolynomial.X ((i,j) : S × S) ∈ orbitRelationIdeal ev (fun t (u : S × S) => B t u.1 u.2) Z := by
      rw [mem_orbitRelationIdeal]
      intro t _
      simpa only [eval₂Hom_X'] using wt t i j ne
    have zero := transport (MvPolynomial.X (i,j)) mem
    rw [eval₂Hom_X'] at zero
    exact Germ.coe_eq.mp zero
  have entry (i j : S) : ∀ᶠ x in 𝓝 x₀, Ψ x i j = Ψ' x i j := by
    by_cases same : w i = w j
    · exact Eventually.of_forall fun x => by simp [Ψ', same]
    · simpa only [Ψ', if_neg same] using off i j same
  have all : Ψ =ᶠ[𝓝 x₀] Ψ' := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (entry i)] with x he
    exact Matrix.ext he
  exact ⟨Ψ', fun x i j ne => if_neg ne, all, all.self_of_nhds⟩

theorem rayMonomialGauge_normalize {S W : Type} [Fintype S] [DecidableEq S]
    [AddCommMonoid W] (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (S₀ T : Matrix S S K) (Swt : RayWeightPreserving w S₀) (Twt : RayWeightPreserving w T)
    (g inv : Matrix S S K) (gi : g*inv = 1) (ig : inv*g = 1)
    (relation : g*S₀ = T) (un : IsUnit S₀) :
    let G := RayGradeMonomials w d
    ∃ a ai : Matrix G G K, a*ai = 1 ∧ ai*a = 1 ∧
      a * rayMonomialMatrix w d S₀ Swt = rayMonomialMatrix w d T Twt := by
  obtain ⟨u, rfl⟩ := un
  let S₁ : Matrix S S K := ↑(u⁻¹ : (Matrix S S K)ˣ)
  have ss : (u : Matrix S S K)*S₁ = 1 := u.val_inv
  have sr : S₁*(u : Matrix S S K) = 1 := u.inv_val
  have wt1 := Swt.inverse ss sr
  have gEq : g = T*S₁ := by rw [← relation, mul_assoc, ss, mul_one]
  have gwt : RayWeightPreserving w g := by rw [gEq]; exact Twt.mul wt1
  have iwt := gwt.inverse gi ig
  let a := rayMonomialMatrix w d g gwt
  let ai := rayMonomialMatrix w d inv iwt
  have same {B D : Matrix S S K} (h : B = D)
      (wb : RayWeightPreserving w B) (wd : RayWeightPreserving w D) :
      rayMonomialMatrix w d B wb = rayMonomialMatrix w d D wd := by subst D; rfl
  have oneWt : RayWeightPreserving w (1 : Matrix S S K) := gi ▸ gwt.mul iwt
  refine ⟨a, ai, ?_, ?_, ?_⟩
  · exact (rayMonomialMatrix_mul w d g inv gwt iwt).symm.trans
      ((same gi _ oneWt).trans (rayMonomialMatrix_one w d oneWt))
  · exact (rayMonomialMatrix_mul w d inv g iwt gwt).symm.trans
      ((same ig _ oneWt).trans (rayMonomialMatrix_one w d oneWt))
  · exact (rayMonomialMatrix_mul w d g (u : Matrix S S K) gwt Swt).symm.trans (same relation _ Twt)

end ArticleI.Manuscript
