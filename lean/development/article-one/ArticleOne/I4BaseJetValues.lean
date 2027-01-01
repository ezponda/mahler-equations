import ArticleOne.I4BaseScale
import ArticleOne.I4BaseJetRank
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {f : Series}

def ordinary (N : S → ℕ) (f : Series) (x : K) (i : Grid N × Fin m) :=
  iteratedDeriv i.2.val (germ (shifts N f i.1)) (embed x)

theorem ordinary_eq (hs : PrimeSet S) (hf : PascalOn (S := S) univ f)
    {x : K} (hx : InDisc x) {y : Grid N × Fin m → ℂ}
    (v : Values (fullW N f m) x y) (i : Grid N × Fin m) :
    ordinary N f x i = embed ((x^i.2.val)⁻¹) * y i := by
  apply analyticJet (fun k => converges (S := S)
    (solution (purePolynomial hs (shiftPure hs hf i.1 k)))) hx
  have t := (v i).mul_left (embed ((x^i.2.val)⁻¹))
  unfold derivativeTerm
  simpa only [fullW,term,weighted,LinearMap.coe_mk,AddHom.coe_mk,PowerSeries.coeff_mk,
    mix,min_eq_right i.2.isLt.le,Nat.sub_eq_zero_of_le i.2.isLt.le,pow_zero,mul_one,map_mul,mul_assoc] using t

set_option maxHeartbeats 600000 in
theorem boxJetValues (arith : I4Dispersa.PureTarget) (hs : PrimeSet S) (sn : S.Nonempty)
    (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m : ℕ) (x : K) (hx : InDisc x) :
    AlgebraicIndependent K (ordinary (m := m) N f x ∘ includeRim) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinary (m := m) N f x))) =
      (boxSize N m : Cardinal) := by
  have p (i : Grid N × Fin m) : I4Dispersa.Pure S (fullW N f m i) :=
    (weightedPure hs hf i.1 i.2.val m).2
  obtain ⟨_,y,v,r,_⟩ := arith S hs x hx _ _ p
  let c (i : Grid N × Fin m) := (x ^ i.2.val)⁻¹
  have nz (i) : c i ≠ 0 := inv_ne_zero (pow_ne_zero _ hx.1)
  have e : ∀ i, ordinary N f x i = algebraMap K ℂ (c i) * y i := ordinary_eq hs hf hx v
  constructor
  · have a : AlgebraicIndependent K (y ∘ includeRim) := by
      obtain ⟨_,u,w,_,eq⟩ := arith S hs x hx _ (rimW (m := m) N f m) (fun i => p (includeRim i))
      have uy : u = y ∘ includeRim := funext fun i => (w i).unique (v (includeRim i))
      rw [← uy]
      rw [generatorsTrivial w (rimWeightedIndependent hs sn hf N m m)] at eq
      exact algebraicIndependent_iff_ker_eq_bot.mpr eq
    exact scaleIndependent (c ∘ includeRim) (fun i => nz _) (fun i => e (includeRim i)) a
  · rw [scaleField c nz e,r,weightedRank hs sn hf]
end I4Base
