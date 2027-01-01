import Core.Contract174
import Core.Return174
import Core.ThreeLaurent174
namespace II174
open II106 II150 II155 IntermediateField
variable {C Γ I : Type} [Field C] [IsAlgClosed C] [LinearOrderedCommGroupWithZero Γ]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] {G : I → Type}
    (t : Data l q I G) (w : Setup C q) (cop : Nat.Coprime q l)
    (test : II106.tests C t)
    (v : Valuation (O C) Γ) (hc : ∀ c : C, c ≠ 0 → v (w.world.c c) = 1)
    (hx : v w.world.x < 1)
include cop test hc hx in
theorem fullK3 (i : I) (m : ℕ) (hm : valid l q m)
    (S : Finset (G i)) (r : G i → C) (nz : ∃ g ∈ S, r g ≠ 0) :
    ¬ ∃ f : O C, v f < 1 ∧ f =
      (∑ g ∈ S, w.world.c (r g) * weightAt w.world m (t.p i g) /
        (1 - (w.world.x^m)^(t.a i g))^(t.b i g)) +
      weightAt w.world m (t.A i) * w.world.σ f + weightAt w.world m (t.B i) * (w.world.σ f)^l := by
  rintro ⟨f,small,h⟩
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  let D := ∑ g ∈ S, II106.rf (Polynomial.C (r g) * red C (t.p i g)) /
    II106.rf ((1-Polynomial.X^(t.a i g))^(t.b i g))
  let A := II106.rf (red C (t.A i))
  let B := II106.rf (red C (t.B i))
  let ρ := rho w m hm.1
  let x := w.world.x^m
  let σ : O C ≃ₐ[C] O C := { w.σ with commutes' := fun c => w.world.fix c }
  have eq : f = ρ D + ρ A * σ f + ρ B * (σ f)^l := by
    simp only [D,A,B,ρ,map_sum,map_div₀,rho_rf,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,Polynomial.eval₂_X]
    exact h
  have move : σ x = x^q := by
    unfold x
    rw [map_pow,show σ w.world.x = w.world.x^q from w.world.move,pow_right_comm]
  have tx : Transcendental C x := by
    apply Transcendental.pow _ hm.1
    rintro ⟨P,hP,e⟩
    exact hP (w.world.transcendental P e)
  have mem (z) : ρ z ∈ C⟮x⟯ :=
    rat_mem C⟮x⟯ ρ (fun c => by
        rw [show ρ (RatFunc.C c) = _ from rho_C w m hm.1 c]
        exact IntermediateField.algebraMap_mem _ _)
      (by rw [show ρ RatFunc.X = x from rho_X w m hm.1];exact mem_adjoin_simple_self _ _) z
  have stable : f ∈ C⟮x,σ f⟯ := by
    have le : C⟮x⟯ ≤ C⟮x,σ f⟯ := adjoin_simple_le_iff.mpr (mem_adjoin_pair_left C _ _)
    have sf := mem_adjoin_pair_right C x (σ f)
    conv_rhs => rw [eq]
    exact add_mem (add_mem (le (mem D)) (mul_mem (le (mem A)) sf))
      (mul_mem (le (mem B)) (pow_mem sf _))

  have hq := w.a.pos
  have unitq : (q:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l];exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have alg : Algebra.IsAlgebraic C⟮x⟯ (O C) := mainAlgebraic w m hm.1
  obtain ⟨e,ξ,u,ep,_,pow,act,_,gen⟩ := Orbit.curve x f tx σ move stable hq unitq
  have vx : v x < 1 := by unfold x;rw [map_pow];exact pow_lt_one₀ zero_le hx hm.1.ne'
  have hc' : ∀ c : C, c ≠ 0 → v (algebraMap C (O C) c) = 1 := hc
  have bound (P : Polynomial C) : v (ρ (II106.rf P)) ≤ 1 := by
    unfold ρ
    rw [rho_rf]
    exact Values.bound v hc' x vx P
  have hf := Contract.rational v hc' σ hq move (mem A) (mem B) (mem D)
    (bound _) (bound _) eq tx.ne_zero vx small ep pow act gen
  obtain ⟨P,Q,he⟩ := (mem_adjoin_simple_iff C f).mp hf
  let z := II106.rf P / II106.rf Q
  have E : ρ z = f := by
    unfold ρ z
    rw [map_div₀,rho_rf,rho_rf]
    first | exact he | exact he.symm
  have pos := Laurent.positive w m hm.1 v hc vx z (by change v (ρ z) < 1;rwa [E])
  apply (test.2.2.2 i).2.2 S r nz
  refine ⟨z,pos.2,pos.1,?_⟩
  change z - A * sig q z - B * (sig q z)^l = D
  apply ρ.injective
  rw [map_sub,map_sub,map_mul,map_mul,map_pow,
    show ρ (sig q z) = σ (ρ z) from (rho_sig w m hm.1 z).symm,E]
  linear_combination eq
end II174
