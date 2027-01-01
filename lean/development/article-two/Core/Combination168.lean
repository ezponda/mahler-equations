import Core.Relation168
namespace II168
open II106 II150 II155
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] {t : Data l q I G}

theorem combination (w : Setup C q) (loc : Local21 t w.world) (c : I) (m : ℕ)
    (hm : valid l q m) {v : ℕ} (η : G c → Fin v → C)
    (ind : ∀ g, LinearIndependent (ZMod l) (η g)) (x : G c → Fin v → E C)
    (S : Finset (G c))
    (pos : ∀ g ∈ S, ∀ k, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x g k = w.world.ps y)
    (eq : ∀ g ∈ S, ∀ k, x g k =
      w.world.inc (w.world.c (η g k) * weightAt w.world m (t.p c g) /
        (1 - (w.world.x^m)^(t.a c g))^(t.b c g)) +
      w.world.inc (weightAt w.world m (t.A c)) * w.a.τ (x g k) +
      w.world.inc (weightAt w.world m (t.B c)) * (w.a.τ (x g k))^l)
    (γ : G c → Fin v → ZMod l)
    (nz : ∃ g ∈ S, ∃ k, γ g k ≠ 0) (z : O C)
    (sum : ∑ g ∈ S, ∑ k, w.world.inc (w.world.c (algebraMap (ZMod l) C (γ g k))) * x g k =
      w.world.inc z) : False := by
  let d (g : G c) (k : Fin v) := algebraMap (ZMod l) C (γ g k)
  let r (g : G c) := ∑ k, d g k * η g k
  have nr : ∃ g ∈ S, r g ≠ 0 := by
    obtain ⟨g,hg,k,hk⟩ := nz
    refine ⟨g,hg,fun h => hk ((Fintype.linearIndependent_iff.mp (ind g)) (γ g) ?_ k)⟩
    simpa only [Algebra.smul_def] using h
  apply (loc.2.2.2 c m hm).2.2 S r nr
  refine ⟨z,?_,?_⟩
  · choose! y hy ey using pos
    refine ⟨∑ g ∈ S, ∑ k, PowerSeries.C (d g k) * y g k,?_,?_⟩
    · rw [map_sum]
      apply Finset.sum_eq_zero
      intro g hg
      simp [PowerSeries.coeff_C_mul,hy g hg]
    · rw [← sum,map_sum]
      apply Finset.sum_congr rfl
      intro g hg
      simp only [map_sum,map_mul,w.world.atC,ey g hg,d]
  let : CharP (E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  let D (g : G c) (k : Fin v) := w.world.inc (w.world.c (d g k))
  let Y (g : G c) (k : Fin v) := w.a.τ (x g k)
  have f (g k) : D g k ^ l = D g k := by
    unfold D d
    rw [← map_pow,← map_pow,← map_pow,ZMod.pow_card]
  have e (g k) : w.a.τ (D g k) = D g k :=
    (w.comm _).symm.trans (congrArg w.world.inc (w.world.fix _))
  change ∑ g ∈ S, ∑ k, D g k * x g k = _ at sum
  have T : w.world.inc (w.world.σ z) = ∑ g ∈ S, ∑ k, D g k * Y g k := by
    rw [show w.world.inc (w.world.σ z) = w.a.τ (w.world.inc z) from w.comm z,← sum]
    simp only [map_sum,map_mul,e,Y]
  have U : (w.world.inc (w.world.σ z))^l = ∑ g ∈ S, ∑ k, D g k * (Y g k)^l := by
    rw [T,← frobenius_def]
    simp only [map_sum]
    simp only [frobenius_def,mul_pow,f]
  apply w.world.inc.injective
  rw [← sum,map_add,map_add,map_mul,map_mul,map_pow,U,T,map_sum]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [r,map_sum,Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => rhs; rw [eq g hg]
  simp only [map_mul,map_div₀,D,Y]
  ring
end II168
