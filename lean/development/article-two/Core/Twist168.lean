import Core.Mix168
noncomputable section
namespace II168
open Finset
variable {J Ω : Type} [Field Ω] {v n : ℕ}

def bundle (l : ℕ) (A B D : J → Ω) (U : Matrix (Fin v) (Fin v) Ω)
    (x : (J × Fin v) × Fin n → Ω) (z : (J × Fin v) × Fin n) :=
  A z.1.1*x z + B z.1.1 * (∑ k, U z.1.2 k * (x ((z.1.1,k),z.2))^l) +
    if h : 0 < z.2.val then D z.1.1 * x (z.1,⟨z.2.val-1,by omega⟩) else 0

theorem mixComm (σ : Ω ≃+* Ω) (M : Matrix (Fin v) (Fin v) Ω)
    (fix : ∀ i j, σ (M i j) = M i j) (x : (J × Fin v) × Fin n → Ω) :
    mix M (σ ∘ x) = σ ∘ mix M x := by
  funext z
  simp only [mix,Function.comp_apply,map_sum,map_mul,fix]

theorem twist {l : ℕ} [Fact l.Prime] [CharP Ω l] (A B D : J → Ω)
    (M U : Matrix (Fin v) (Fin v) Ω) (tw : ∀ i j, (∑ k,M i k*U k j)=(M i j)^l)
    (x : (J × Fin v) × Fin n → Ω) :
    mix M (bundle l A B D U x) =
    lines l (A ∘ Prod.fst) (B ∘ Prod.fst) (D ∘ Prod.fst) n (mix M x) := by
  funext z
  simp only [mix,bundle,lines,Function.comp_apply,sum_pow_char,mul_pow,mul_add,sum_add_distrib]
  congr 1
  · congr 1
    · rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← tw,sum_mul,mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  by_cases h : 0 < z.2.val
  · simp only [dite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  simp [h]
end II168
