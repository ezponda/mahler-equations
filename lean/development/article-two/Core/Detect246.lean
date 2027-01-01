import Core.Character246
noncomputable section
namespace II246
open Finsupp II176
variable {k : Type} [Field k] (f : kˣ →* ℂ)
def hat (d : kˣ →₀ ℚ) (n : ℕ) := d.sum fun x r => (r:ℂ) * f x ^ n
theorem push (q : ℕ) (d : kˣ →₀ ℚ) (n : ℕ) :
    hat f (W q d) n = hat f d (q*n) := by
  unfold hat W
  rw [lmapDomain_apply,sum_mapDomain_index]
  · simp [map_pow,pow_mul]
  · intros; simp
  intros; simp [add_mul]
theorem detects (inj : Function.Injective f) (d : kˣ →₀ ℚ) (h : ∀ n, hat f d n = 0) : d = 0 := by
  let g (x : kˣ) : Multiplicative ℕ →* ℂ :=
    { toFun := fun n => f x ^ n.toAdd
      map_one' := pow_zero _
      map_mul' := fun a b => pow_add _ _ _ }
  have gi : Function.Injective g := by
    intro x y e
    apply inj
    simpa [g] using DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  have lin := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp g gi
  have E : ∑ x ∈ d.support, (d x:ℂ) • (g x : Multiplicative ℕ → ℂ) = 0 := by
    funext n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact h n.toAdd
  have H := linearIndependent_iff'.mp lin d.support (fun x => (d x:ℂ)) E
  ext x
  by_cases hx : x ∈ d.support
  · exact_mod_cast H x hx
  exact notMem_support_iff.mp hx
end II246
