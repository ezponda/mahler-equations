import ReciprocalMonomialRanks
import RaySeparateAlgebraicGerms
import RayRectangularMonomials

/-! A selected algebraically independent family supplies a full
rectangular array of independent monomials in the actual companion
germs. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

theorem rayRectangularLowerBound {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
    {J : I → Type} [∀ i, Fintype (J i)] (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j))
    (ξ : I → ℂ) (inside : ∀ i, ‖ξ i‖ < 1) (pick : U ↪ (Σ i, J i)) (H : ℕ) :
    let G := rayAnalyticGermRing ξ
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing G
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    letI : Algebra A E := A.toAlgebra
    let d (i : I) := Fintype.card (J i)*H
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    let g (j : L) := rayAnalyticGermOf ξ (fun z => rayAnalyticBlockMonomials x z d j)
      (rayAnalyticBlockMonomials_analytic x conv ξ inside d j)
    AlgebraicIndependent A (fun k : U =>
      algebraMap G E (raySeparateGerm ξ inside (pick k).1 (x (pick k).1 (pick k).2)
        (conv (pick k).1 (pick k).2))) →
    (H+1)^(Fintype.card U) ≤
      Module.finrank A (Submodule.span A (Set.range fun j => algebraMap G E (g j))) := by
  classical
  dsimp only
  intro ind
  let G := rayAnalyticGermRing ξ
  let F := FractionRing (MvPolynomial I K)
  let E := FractionRing G
  letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
  let A := algebraicClosure F E
  letI : Algebra A E := A.toAlgebra
  let d (i : I) := Fintype.card (J i)*H
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  let g (j : L) := rayAnalyticGermOf ξ (fun z => rayAnalyticBlockMonomials x z d j)
    (rayAnalyticBlockMonomials_analytic x conv ξ inside d j)
  let f (k : U) := raySeparateGerm ξ inside (pick k).1 (x (pick k).1 (pick k).2) (conv (pick k).1 (pick k).2)
  let S := U → Fin (H+1)
  let ex (s : S) : U →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => (s k).val)
  have exInjective : Function.Injective ex := by
    intro a b eq
    funext j
    exact Fin.ext (DFunLike.congr_fun eq j)
  let extEx (s : S) : (Σ i, J i) → Fin (H+1) := fun j =>
    ⟨(ex s).embDomain pick j, by
      by_cases chosen : j ∈ Set.range pick
      · obtain ⟨k, rfl⟩ := chosen
        rw [Finsupp.embDomain_apply_self]
        exact (s k).isLt
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ chosen]
        exact Nat.succ_pos H⟩
  let padded (s : S) := rayPadRectangular H (extEx s)
  have equation (s : S) : g (padded s) = (ex s).prod (fun k n => f k ^ n) := by
    apply Subtype.val_injective
    let ρ := Germ.coeRingHom (R := ℂ) (𝓝 ξ)
    have base : ∀ᶠ z in 𝓝 ξ,
        rayAnalyticBlockMonomials x z d (padded s) = (ex s).prod (fun k n => rayAnalyticSum
          (x (pick k).1 (pick k).2) (z (pick k).1) ^ n) := by
      apply Filter.Eventually.of_forall
      intro z
      rw [rayPadRectangular_value]
      let T := Σ i, J i
      let term (j : T) (n : ℕ) := rayAnalyticSum (x j.1 j.2) (z j.1) ^ n
      change ∏ j, term j ((ex s).embDomain pick j) = (ex s).prod (fun k n => term (pick k) n)
      rw [← Finsupp.prod_fintype _ term (fun _ => pow_zero _)]
      exact Finsupp.prod_embDomain
    apply (Germ.coe_eq.mpr base).trans
    let term (k : U) : (I → ℂ) → ℂ := fun z => rayAnalyticSum (x (pick k).1 (pick k).2) (z (pick k).1)
    have asFun : (fun z => (ex s).prod (fun k n => term k z ^ n)) =
        (ex s).prod (fun k n => term k ^ n) := by
      funext z
      simp only [Finsupp.prod, Finset.prod_apply, Pi.pow_apply]
    change ρ (fun z : I → ℂ => (ex s).prod (fun k n => term k z ^ n)) =
      G.subtype ((ex s).prod (fun k n => f k ^ n))
    rw [asFun]
    simp only [Finsupp.prod, map_prod, map_pow]
    exact Finset.prod_congr rfl fun _ _ => rfl
  let v (k : U) := algebraMap G E (f k)
  change AlgebraicIndependent A v at ind
  have monos := (basisMonomials U A).linearIndependent
  rw [coe_basisMonomials] at monos
  have indepMonos := ((monos.map' (aeval v).toLinearMap (LinearMap.ker_eq_bot.mpr ind)).comp ex exInjective)
  have read (s : S) : aeval v (monomial (ex s) (1 : A)) = algebraMap G E (g (padded s)) := by
    rw [equation, aeval_def, eval₂_monomial, map_one, one_mul]
    simp only [Finsupp.prod, map_prod, map_pow, v]
  have exactFamily : (fun s : S => algebraMap G E (g (padded s))) =
      (fun s : S => aeval v (monomial (ex s) (1 : A))) := funext fun s => (read s).symm
  have li : LinearIndependent A (fun s : S => algebraMap G E (g (padded s))) := by
    rw [exactFamily]
    exact indepMonos
  let B := Submodule.span A (Set.range fun j : L => algebraMap G E (g j))
  haveI : Module.Finite A B := Module.Finite.span_of_finite A (Set.finite_range _)
  let vB (s : S) : B := ⟨algebraMap G E (g (padded s)),
    Submodule.subset_span (Set.mem_range_self (padded s))⟩
  have iB : LinearIndependent A vB := LinearIndependent.of_comp B.subtype li
  simpa only [S, Fintype.card_fun, Fintype.card_fin] using iB.fintype_card_le_finrank

end ArticleI.Manuscript
