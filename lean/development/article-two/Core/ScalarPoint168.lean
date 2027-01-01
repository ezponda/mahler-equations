import Core.VectorPoint168
noncomputable section
namespace II168
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def basis (d : Pair l j T J) (w : Setup C q) (η : Fin d.P.natDegree → C) :=
  Matrix.of fun i k : Fin d.P.natDegree => w.world.c (η i ^ (l^k.val))

variable (η : Fin d.P.natDegree → C)

omit [CharP C l] [Algebra (ZMod l) C] in
theorem seedMix :
    mix ((basis d w η).map w.world.inc) (w.world.inc ∘ (origin (d:=d) g w)) =
      w.world.inc ∘ (forcing w (bs g) (ms g) (n:=d.Q.natDegree) t η) := by
  funext z
  unfold mix
  let k : Fin d.P.natDegree := ⟨0,d.p0⟩
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · by_cases h : z.2.val = 0
    · simp [k,origin,forcing,h,basis,mul_div_assoc]
    · simp [k,origin,forcing,h]
  · intro j _ hj
    have H : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [origin,H]

theorem mixPos (co : Coherent w.a.pos a) (i : Plane g d) :
    ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧
      mix ((basis d w η).map w.world.inc) (baseX g a gp w) i = w.world.ps y := by
  choose Y zero E using fun z => positive g a gp w co _ (anchor_order g a gp z)
  refine ⟨∑ k : Fin d.P.natDegree, PowerSeries.C (η i.1.2 ^ (l^k.val)) *
    Y ((i.1.1,k),i.2),?_,?_⟩
  · simp only [map_sum,PowerSeries.coeff_C_mul,zero,mul_zero,sum_const_zero]
  · simp only [mix,baseX,Function.comp_apply,E,map_sum,map_mul,w.world.atC]
    rfl

include rep in
theorem mixSol (co : Coherent w.a.pos a)
    (tw : ∀ i j, (∑ k, basis d w η i k * mat d w k j) = (basis d w η i j)^l) :
    let x := mix ((basis d w η).map w.world.inc) (baseX g a gp w)
    ∀ i, w.world.inc (forcing w (bs g) (ms g) t η i) +
      mixed w.world.inc l (param w (bs g) (ms g) d.P.natDegree t.A)
        (param w (bs g) (ms g) d.P.natDegree t.B) (param w (bs g) (ms g) d.P.natDegree t.D)
        d.Q.natDegree (w.a.τ ∘ x) i = x i := by
  intro x i
  let : CharP (II155.E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  let N := (basis d w η).map w.world.inc
  have H (i j) : (∑ k, N i k * (mat d w).map w.world.inc k j) = (N i j)^l := by
    simpa only [N,Matrix.map_apply,map_sum,map_pow,map_mul] using congrArg w.world.inc (tw i j)
  have f (i j) : w.a.τ (N i j) = N i j :=
    (w.comm _).symm.trans (congrArg w.world.inc (w.world.fix _))
  have plus (y z : Plane g d → II155.E C) : mix N (y+z) = mix N y + mix N z := by
    ext k
    simp [mix,mul_add,sum_add_distrib]
  have E := congrArg (mix N) (vectorPoint g a gp r rep w co)
  rw [plus,twist _ _ _ N _ H,mixComm _ _ f,show
      mix N (w.world.inc ∘ (origin (d:=d) g w)) = _ from seedMix g w η] at E
  exact congrFun E.symm i

variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem mixDen (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (inv : IsUnit (basis d w η))
    (tw : ∀ i j, (∑ k, basis d w η i k * mat d w k j) = (basis d w η i j)^l) :
    KDense (fun y => lines l (param w (bs g) (ms g) d.P.natDegree t.A)
      (param w (bs g) (ms g) d.P.natDegree t.B) (param w (bs g) (ms g) d.P.natDegree t.D)
      d.Q.natDegree (w.σ ∘ y)) := by
  let f (y : Plane g d → O C) := bundle l (Wt g w t.A) (Wt g w t.B) (Wt g w t.D)
    (mat d w) (w.σ ∘ y)
  have D : KDense f := densityDown (bottom g r w) f _ (anchor_inj g a gp)
    (aligned g a gp r rep w) (firstLevel g a gp r rep w loc cop)
  apply mixDense _ inv f _ _ D
  intro y
  unfold f
  rw [twist _ _ _ _ _ tw,mixComm w.σ (basis d w η) (fun _ _ => w.world.fix _)]
  rfl
end II168
namespace II168
open II106 II150 II155
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q v n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : Local21 t w.world)
    (b : J → Σ i, G i) (m : J → ℕ)

include loc in
theorem anyGeneric (hn : 0 < n) (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : (J × Fin v) × Fin n → E C)
    (pos : ∀ i, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x i = w.world.ps y)
    (sol : ∀ i, w.world.inc (forcing w b m t η i) +
      mixed w.world.inc l (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
        n (w.a.τ ∘ x) i = x i)
    (den : II166.KDense (fun y => lines l (param w b m v t.A) (param w b m v t.B)
      (param w b m v t.D) n (w.σ ∘ y))) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc x) := by
  cases n with
  | zero => omega
  | succ n => exact generic w loc b m unique hm η ind x pos sol den
end II168
namespace II168
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
include rep in
theorem genericZero (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc (baseX g a gp w)) := by
  obtain ⟨η,li,inv,tw⟩ := II164.moore (l:=l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  have inv' : IsUnit (basis d w η) := inv.map w.world.c.mapMatrix
  have tw' (i j) : ∑ k, basis d w η i k * mat d w k j = (basis d w η i j)^l := by
    simpa only [basis,mat,U,Matrix.of_apply,map_sum,map_mul,map_pow] using congrArg w.world.c (tw i j)
  apply mixInj _ _ inv'
  exact anyGeneric w loc (bs g) (ms g) d.q0 (uniqueRoot g)
    (fun z => g.validSite z.1 z.2) η li _ (mixPos g a gp w η co)
    (mixSol g a gp r rep w η co tw') (mixDen g a gp r rep w η loc cop inv' tw')
end II168
