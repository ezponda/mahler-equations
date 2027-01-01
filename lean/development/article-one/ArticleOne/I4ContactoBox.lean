import ArticleOne.I4ContactoLocalR4
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {m b : ℕ}

def latticePoly (basis : Fin m → MvPolynomial I K) (z : Fin m → Fin (b+1)) :=
  ∑ i, ((z i).val : K) • basis i

theorem latticeInjective (basis : Fin m → MvPolynomial I K) (li : LinearIndependent ℚ basis) :
    Function.Injective (latticePoly (b:=b) basis) := by
  intro u v e
  have E (z : Fin m → Fin (b+1)) : latticePoly basis z =
      ∑ i, ((z i).val : ℚ) • basis i := by
    unfold latticePoly
    simp only [Nat.cast_smul_eq_nsmul]
  rw [E,E] at e
  have t := Fintype.linearIndependent_iff.mp li
    (fun i => ((u i).val:ℚ) - (v i).val) (by simp only [sub_smul,sum_sub_distrib,e,sub_self])
  funext i
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp (t i))

theorem latticeCost (φ : K →+* F) (y : I → F) (basis : Fin m → MvPolynomial I K)
    (z : Fin m → Fin (b+1)) {A : ℝ}
    (h : ∀ i, ‖eval₂Hom φ y (basis i)‖ ≤ A) :
    ‖eval₂Hom φ y (latticePoly basis z)‖ ≤ m*((b:ℝ)*A) := by
  rw [latticePoly,map_sum]
  apply (norm_sum_le _ _).trans
  have step (i : Fin m) : ‖eval₂Hom φ y (((z i).val:K) • basis i)‖ ≤ (b:ℝ)*A := by
    rw [← C_mul',map_mul,eval₂Hom_C,map_natCast,norm_mul]
    have l (n : ℕ) : ‖(n:F)‖ ≤ (n:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,Nat.cast_succ]
        exact (norm_add_le _ _).trans (add_le_add ih norm_one.le)
    exact mul_le_mul ((l _).trans (by exact_mod_cast (Nat.le_of_lt_succ (z i).isLt)))
      (h i) (norm_nonneg _) (by positivity)
  simpa using sum_le_sum (s:=univ) (fun i _ => step i)
