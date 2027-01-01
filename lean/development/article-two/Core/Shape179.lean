import Core.Main159
noncomputable section
namespace II179
open II150 II156 II159 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {β : Type} [Fintype β] {s : Columns l j G}

structure Layout (s : Columns l j G) (d : β → ℕ) (J : ℕ) where
  sites : β → Finset ℕ
  height : β → ℕ → ℕ
  enum : Fin s.count ≃ (Σ b : β, Fin (d b) × Fin (J+1) × ↥(sites b))
  label : ∀ i, s.site i = (enum i).2.2.2.val
  len : ∀ i, s.len i = height (enum i).1 (s.site i)

variable {d : β → ℕ} {J : ℕ}
omit [CharZero K] in
theorem dimension (D : Layout s d J) :
    s.dim = ∑ b, d b*(J+1)* ∑ m ∈ D.sites b, D.height b m := by
  have E := Fintype.card_congr s.index
  rw [Fintype.card_fin,Fintype.card_sigma] at E
  simp only [Fintype.card_fin,D.len,D.label] at E
  rw [E,Equiv.sum_comp D.enum (fun z => D.height z.1 z.2.2.2.val),Fintype.sum_sigma]
  apply sum_congr rfl
  intro b _
  simp [Fintype.sum_prod_type,Finset.sum_attach,mul_assoc]

omit [CharZero K] in
theorem dimBound (D : Layout s d J) (M N : ℕ)
    (bound : ∀ b, ∀ m ∈ D.sites b, 0 < m ∧ m ≤ M ∧ D.height b m ≤ N) :
    s.dim ≤ (∑ b, d b*(J+1))*M*N := by
  rw [dimension D,sum_mul,sum_mul]
  apply sum_le_sum
  intro b _
  rw [mul_assoc _ M N]
  apply Nat.mul_le_mul_left
  apply (sum_le_sum (s:=D.sites b) (fun m h => (bound b m h).2.2)).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have sub : D.sites b ⊆ Icc 1 M := fun m h => mem_Icc.mpr ⟨(bound b m h).1,(bound b m h).2.1⟩
  simpa using card_le_card sub
end II179
