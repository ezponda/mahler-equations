import Core.Common168
import Core.Family168
import Core.Algebraic168
noncomputable section
namespace II168
open II106 II150 II155
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q v n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : Local21 t w.world)
    (b : J → Σ i, G i) (m : J → ℕ)

def forcing (t : Data l q I G) (η : Fin v → C)
    (i : (J × Fin v) × Fin n) : O C :=
  if i.2.val = 0 then
    w.world.c (η i.1.2) * weightAt w.world (m i.1.1) (t.p (b i.1.1).1 (b i.1.1).2) /
      (1 - (w.world.x^(m i.1.1))^(t.a (b i.1.1).1 (b i.1.1).2))^(t.b (b i.1.1).1 (b i.1.1).2)
  else 0

def param (v : ℕ) (p : I → Polynomial ℚ) : J × Fin v → O C :=
  coeffs w (fun i => (b i.1).1) (fun i => m i.1) p

include loc in
theorem generic (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : (J × Fin v) × Fin (n+1) → E C)
    (pos : ∀ i, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x i = w.world.ps y)
    (sol : ∀ i, w.world.inc (forcing w b m t η i) +
      mixed w.world.inc l (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
        (n+1) (w.a.τ ∘ x) i = x i)
    (den : II166.KDense (fun y => lines l (param w b m v t.A) (param w b m v t.B)
      (param w b m v t.D) (n+1) (w.σ ∘ y))) :
    Function.Injective (MvPolynomial.eval₂Hom w.world.inc x) := by
  classical
  obtain ⟨ord,ear⟩ := order (K:=J × Fin v) (N:=n+1)
  let := ord
  apply (injective_iff_map_eq_zero _).mpr
  intro P van
  by_contra nz
  have H := reduce (param w b m v t.A) (param w b m v t.B) (param w b m v t.D)
    ear w.world.inc w.σ w.a.τ (fun a => (w.comm a).symm) x (forcing w b m t η)
    sol (fun i => (loc.2.1 (b i.1).1 _ (hm i.1)).1)
    (fun i => (loc.2.1 (b i.1).1 _ (hm i.1)).2.1) den ⟨P,nz,van⟩
  obtain ⟨R,γ,⟨j,k⟩,d,lin,add,nonzero,same,sum⟩ :=
    common w loc (fun i : J × Fin v => (b i.1).1) (fun i => m i.1) (fun i => hm i.1) x H
  let : CharP (E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  let : Algebra (ZMod l) (O C) := (w.world.c.comp (algebraMap (ZMod l) C)).toAlgebra
  obtain ⟨z,hz⟩ := extract w.world.inc R lin add (fun i => x (i,0)) γ d sum
  rw [Fintype.sum_prod_type] at hz
  apply family w loc b m unique hm η ind (fun i k => x ((i,k),0))
    (fun i k => pos _) _ (fun i k => γ (i,k)) j k nonzero (fun i k => same (i,k)) z hz
  intro i r
  have eq := sol ((i,r),0)
  have base (Y : (J × Fin v) × Fin (n+1) → E C) (A B D : J × Fin v → E C) :
      lines l A B D (n+1) Y ((i,r),0) =
      A (i,r) * Y ((i,r),0) + B (i,r) * Y ((i,r),0)^l := by
    exact add_zero _
  unfold mixed at eq
  rw [base,← add_assoc] at eq
  exact eq.symm
end II168
