import Core.Main204
import Core.Pair176
noncomputable section
namespace II209
open II106 II150 II155 II174 PowerSeries
variable {k I : Type} [Field k] {l q : ℕ} [hp : Fact l.Prime] [CharP k l] [IsAlgClosed k]
    {G : I → Type} (t : Data l q I G) (w : Setup k q)

omit [IsAlgClosed k] in
theorem tiny (f : RatFunc k) (reg : f.denom.eval 0 ≠ 0) (zero : f.num.eval 0 = 0) :
    w.world.tiny (rho w 1 one_pos f) := by
  refine ⟨f.num.toPowerSeries * f.denom.toPowerSeries⁻¹,?_,?_⟩
  · rw [coeff_zero_eq_constantCoeff,map_mul,Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero,zero,zero_mul]
  have h := congrArg w.world.ps (PowerSeries.mul_inv_cancel f.denom.toPowerSeries
    (by rw [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero];exact reg))
  rw [map_mul,map_one] at h
  conv_lhs => rw [← RatFunc.num_div_denom f]
  change w.world.inc (rho w 1 one_pos (rf f.num / rf f.denom)) = _
  rw [map_div₀,rho_rf,rho_rf,map_div₀,expandedPoly w 1 one_pos,expandedPoly w 1 one_pos,
    expand_one_apply,expand_one_apply,div_eq_mul_inv,map_mul,inv_eq_of_mul_eq_one_right h]

theorem reverseTests (loc : Local21 t w.world) (cop : Nat.Coprime q l) :
    tests k t := by
  have v : valid l q 1 := ⟨one_pos,Nat.coprime_one_left _⟩
  have non (P : Polynomial ℚ) (h : weightAt w.world 1 P ≠ 0) : red k P ≠ 0 := by
    intro e
    apply h
    simp [weightAt,e]
  have an := fun i => non _ (loc.2.1 i 1 v).1
  obtain ⟨h1,h2⟩ := (II176.iff23 t w an cop).mpr loc.2.2.1
  refine ⟨fun i => mul_ne_zero (mul_ne_zero (an i) (non _ (loc.2.1 i 1 v).2.1))
    (non _ (loc.2.1 i 1 v).2.2),h1,h2,fun i => ?_⟩
  obtain ⟨coupled,log,seed⟩ := loc.2.2.2 i 1 v
  have act : w.world.σ = w.σ := rfl
  let r := rho w 1 one_pos
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,e,f⟩
    apply coupled
    refine ⟨r a,r b,?_,?_⟩
    · simpa only [act,r,map_sub,map_div₀,rho_weight,← rho_sig] using congrArg (rho w 1 one_pos) e
    · simpa only [act,r,map_sub,map_mul,map_pow,map_div₀,rho_weight,← rho_sig] using
        congrArg (rho w 1 one_pos) f
  · rintro n ⟨a,e⟩
    apply log n
    refine ⟨r a,?_⟩
    simpa only [act,r,map_sub,map_mul,map_add,map_natCast,map_div₀,rho_rf,← rho_sig,weightAt] using
      congrArg (rho w 1 one_pos) e
  · rintro S c nz ⟨a,reg,zero,e⟩
    apply seed S c nz
    refine ⟨r a,tiny w a reg zero,?_⟩
    have H := congrArg (rho w 1 one_pos) e
    simp only [map_sub,map_mul,map_pow,map_sum,map_div₀,rho_rf,← rho_sig,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,
      Polynomial.eval₂_X] at H
    exact (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp H)).trans (by unfold weightAt r; rw [act]; abel)
end II209
namespace II209

open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II168 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]

include rep in
theorem generic (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    scalarGeneric g.columns w.world ∧
      Function.Injective (eval₂Hom w.world.inc (point g.columns w.world)) := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  have test := reverseTests t w loc cop
  have gen := II169.generic g a gp r rep w loc cop test co
  refine ⟨gen, (injective_iff_map_eq_zero _).mpr ?_⟩
  have den := II164.liftDensity g a gp r rep w cop test (II166.firstLevel g a gp r rep w loc cop)
  have st := II162.translate g a gp r rep w co cop test gen
  have full : dense (stabilizer g.columns w.world) := fun P h => den P (fun z hz => h z (st hz))
  intro P van
  have eq : MvPolynomial.map w.world.inc P = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero,← eval₂_eq_eval_map]
    exact denseLocus g.columns w.world full y P van
  exact MvPolynomial.map_injective (f:=w.world.inc) w.world.inc.injective (eq.trans (map_zero _).symm)
end II209
