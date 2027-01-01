import Core.Three174
import Core.Two174
noncomputable section
namespace II174
open II106 II150 II155 PowerSeries
variable {C I : Type} [Field C] {q m l : ℕ} [hp : Fact l.Prime] {G : I → Type}
    (w : Setup C q) (t : Data l q I G) (i : I) (m : ℕ) (hm : valid l q m)

omit hp in
private theorem divided (P D : Polynomial C) (hD : D.eval 0 ≠ 0) :
    ∃ F : PowerSeries C, w.world.inc (rho w m hm.1 (II106.rf P / II106.rf D)) =
      w.world.ps (expand m hm.1.ne' F) := by
  let f := w.world.ps.comp (expand m hm.1.ne').toRingHom
  have inv := PowerSeries.mul_inv_cancel D.toPowerSeries
    (by rw [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero]; exact hD)
  have he := congrArg f inv
  rw [map_mul,map_one] at he
  refine ⟨P.toPowerSeries * D.toPowerSeries⁻¹,?_⟩
  rw [map_div₀,rho_rf,rho_rf,map_div₀,expandedPoly w m hm.1,expandedPoly w m hm.1]
  change f P.toPowerSeries / f D.toPowerSeries = f _
  rw [div_eq_mul_inv,map_mul,inv_eq_of_mul_eq_one_right he]

private def inputRat (g : G i) (c : C) :=
  II106.rf (Polynomial.C c * red C (t.p i g)) /
    II106.rf ((1-Polynomial.X^(t.a i g))^(t.b i g))

omit hp in
private theorem totalInput (S : Finset (G i)) (r : G i → C) :
    ∃ F : PowerSeries C, w.world.inc (rho w m hm.1 (∑ g ∈ S, inputRat t i g (r g))) =
      w.world.ps (expand m hm.1.ne' F) := by
  have e (g : G i) : ∃ F : PowerSeries C,
      w.world.inc (rho w m hm.1 (inputRat t i g (r g))) =
      w.world.ps (expand m hm.1.ne' F) := by
    apply divided w m hm
    have ha := ((t.ok i).2.2.2.2 g).2.2.1
    simp [ha.ne']
  choose F hF using e
  exact ⟨∑ g ∈ S, F g,by simp only [map_sum,hF]⟩

omit hp in
private theorem eqInput (S : Finset (G i)) (r : G i → C) :
    rho w m hm.1 (∑ g ∈ S, inputRat t i g (r g)) =
      ∑ g ∈ S, w.world.c (r g) * weightAt w.world m (t.p i g) /
        (1 - (w.world.x^m)^(t.a i g))^(t.b i g) := by
  simp only [map_sum,inputRat,map_div₀,rho_rf,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,Polynomial.eval₂_X,weightAt]

omit hp in
private theorem descend (desc : SeriesDescent w m hm.1 (rho w m hm.1))
    (A B : Polynomial C) (G : RatFunc C) (f : O C)
    (series : ∃ U, w.world.inc (rho w m hm.1 G) = w.world.ps (expand m hm.1.ne' U))
    (tiny : w.world.tiny f)
    (eq : f = rho w m hm.1 G + rho w m hm.1 (II106.rf A) * w.σ f +
      rho w m hm.1 (II106.rf B) * (w.σ f)^l) : ∃ z, rho w m hm.1 z = f := by
  let := (rho w m hm.1).toAlgebra
  apply desc f
  · let T := IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C))
    have sf : w.σ f ∈ T := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    have mem (r : RatFunc C) : rho w m hm.1 r ∈ T := T.algebraMap_mem r
    change f ∈ T
    rw [eq]
    exact T.add_mem (T.add_mem (mem G) (T.mul_mem (mem _) sf))
      (T.mul_mem (mem _) (pow_mem sf l))
  · obtain ⟨U,hU⟩ := series
    obtain ⟨Y,_,hY⟩ := tiny
    have hq := w.a.pos
    have sf : w.world.inc (w.σ f) = w.world.ps (expand q (by omega) Y) := by
      rw [show w.world.inc (w.σ f) = w.a.τ (w.world.inc f) from w.comm f,hY]
      exact w.a.series Y
    have e := congrArg w.world.inc eq
    rw [hY,map_add,map_add,map_mul,map_mul,map_pow,hU,sf,rho_rf,rho_rf,
      expandedPoly w m hm.1,expandedPoly w m hm.1,← map_mul,← map_add,← map_pow,
      ← map_mul,← map_add] at e
    obtain ⟨Z,hZ⟩ := divisibleSupport hm.1 hq l Y A.toPowerSeries B.toPowerSeries U
      (w.world.inj e)
    exact ⟨Z,hY.trans (congrArg w.world.ps hZ)⟩

omit hp in
theorem k3 (w : Setup C q) (t : Data l q I G) (tests : II106.tests C t)
    (i : I) (m : ℕ) (hm : valid l q m)
    (desc : SeriesDescent w m hm.1 (rho w m hm.1))
    (S : Finset (G i)) (r : G i → C) (nz : ∃ g ∈ S, r g ≠ 0) :
    ¬ ∃ f : O C, w.world.tiny f ∧ f =
      (∑ g ∈ S, w.world.c (r g) * weightAt w.world m (t.p i g) /
        (1 - (w.world.x^m)^(t.a i g))^(t.b i g)) +
      weightAt w.world m (t.A i) * w.world.σ f + weightAt w.world m (t.B i) * (w.world.σ f)^l := by
  rintro ⟨f,tiny,h⟩
  let D := ∑ g ∈ S, inputRat t i g (r g)
  let A := II106.rf (red C (t.A i))
  let B := II106.rf (red C (t.B i))
  have eq : f = rho w m hm.1 D + rho w m hm.1 A * w.σ f + rho w m hm.1 B * (w.σ f)^l := by
    unfold D A B
    rw [eqInput w t i m hm,rho_rf,rho_rf]
    exact h
  obtain ⟨z,rfl⟩ := descend w m hm desc _ _ D f (totalInput w t i m hm S r) tiny eq
  have pos := positiveRat w m hm.1 _ (rho_rf w m hm.1) z tiny
  apply (tests.2.2.2 i).2.2 S r nz
  refine ⟨z,pos.1,pos.2,?_⟩
  change z - A * sig q z - B * (sig q z)^l = D
  apply (rho w m hm.1).injective
  rw [map_sub,map_sub,map_mul,map_mul,map_pow,← rho_sig]
  linear_combination eq
end II174
