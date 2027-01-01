import ArticleOne.I4ContactoNorm
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {H G : ℕ}
variable {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]

structure Extension (φ : K →+* F) (L : IntermediateField ℚ K) (η : ℝ) where
  σ : L →ₐ[ℚ] ℂ
  arch : η = 1 → ∀ x : L, ‖φ (x:K)‖ = ‖σ x‖
  finite : η = 0 → ∀ a : K, IsIntegral ℤ a → ‖φ a‖ ≤ 1
  integers : η = 0 → ∀ m : ℕ, 0 < m → (m:ℝ)⁻¹ ≤ ‖(m:F)‖

theorem houseData (p : LocalCosts H G) (φ : K →+* F) (ext : Extension φ L p.η)
    (degree : (Fintype.card (L →ₐ[ℚ] ℂ):ℝ) = p.e)
    (c : K) (nc : c ≠ 0) (D : K) (nd : D ≠ 0) (x : L) (eq : (x:K) = D*c)
    (int : IsIntegral ℤ x) (A B : ℝ) (cost : A+(p.e-p.η)*B ≤ p.err)
    (denom : ‖φ D‖ ≤ exp A)
    (house : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ exp (p.ρ*G+B)) :
    Nonempty (NormData p (φ c)) := by
  have nz : x ≠ 0 := by
    intro h
    rw [h] at eq
    exact mul_ne_zero nd nc eq.symm
  obtain ⟨M,pm,prod,mul⟩ := integralNorm (F := F) x int nz
  let T : Finset (L →ₐ[ℚ] ℂ) := if p.η = 1 then univ.erase ext.σ else univ
  let e := T.equivFin.symm
  let g := fun i => ‖(e i).val x‖
  have card : (T.card:ℝ) = p.e-p.η := by
    rcases p.place with h|h
    · rw [show T = univ by simp [T,h],card_univ,degree,h,sub_zero]
    have a := card_erase_add_one (mem_univ ext.σ)
    have b := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_add,Nat.cast_one,card_univ,degree] at b
    rw [h,show T = univ.erase ext.σ by simp [T,h]]
    linarith
  have pr : ∏ i, g i = ∏ σ ∈ T, ‖σ x‖ := by
    rw [← prod_attach T (fun σ => ‖σ x‖)]
    exact Fintype.prod_equiv e _ _ (fun i => rfl)
  refine ⟨⟨φ D,M,pm,T.card,card,g,fun i => norm_nonneg _,B,A,fun i => house _,by rwa [card],?_,?_⟩⟩
  · intro h
    refine ⟨?_,denom⟩
    rw [pr,← map_mul,← eq,ext.arch h,prod,show T = univ.erase ext.σ by simp [T,h]]
    exact (mul_prod_erase _ _ (mem_univ ext.σ)).symm
  intro h
  refine ⟨?_,denom,?_,ext.integers h M pm⟩
  · rw [pr,show T = univ by simp [T,h],prod]
  rw [← map_mul,← eq,mul φ]
  exact finiteFactor φ x int (ext.finite h)
