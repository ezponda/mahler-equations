import Core.Moore164
import Core.Surj164
namespace II164
open II154 II155 II159 II161
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {T : Tags N G}

theorem mooreApply (C : Type) [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C]
    [CharP (O C) l] (d : Pair l j T J) (n : ℕ) (A B : RatFunc C) (ha : A ≠ 0) (hb : B ≠ 0)
    (z : Fin d.P.natDegree → O C) : ∃ x : Fin d.P.natDegree → O C, ∀ r,
    II155.i C A * x r + ∑ s, II155.i C (vmat C d B n r s) * (x s)^l = z r := by
  by_cases hn : 0 < d.P.natDegree
  · let ρ := redCoeffs l j C
    obtain ⟨η,_,inv,tw⟩ := moore (l := l) d.P d.p hn d.unit ρ
    let φ := ((II155.i C).comp RatFunc.C).comp (iterateFrobenius C l n)
    let M := Matrix.of fun a b : Fin d.P.natDegree => φ (η a ^ (l^b.val))
    let U := Matrix.of fun a b : Fin d.P.natDegree => φ (ρ (II157.mulX d.P a b))
    have inv' : IsUnit M := inv.map φ.mapMatrix
    have tw' (a b) : ∑ r, M a r * U r b = (M a b)^l := by
      simpa only [M,U,Matrix.of_apply,map_sum,map_mul,map_pow] using congrArg φ (tw a b)
    obtain ⟨x,hx⟩ := vector M U inv' tw' (II155.i C A) ((II155.i C B)^(l^n))
      ((map_ne_zero _).mpr ha) (pow_ne_zero _ ((map_ne_zero _).mpr hb)) z
    refine ⟨x, fun r => ?_⟩
    rw [← hx r]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [vmat,U,Matrix.of_apply,φ,ρ,RingHom.comp_apply,iterateFrobenius_def,
      map_pow,map_mul,mul_pow]
  · exact ⟨0,fun r => False.elim (hn (Nat.zero_lt_of_lt r.isLt))⟩

end II164
