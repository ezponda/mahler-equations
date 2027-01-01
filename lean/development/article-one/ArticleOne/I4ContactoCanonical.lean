import ArticleOne.I4ContactoLocal51
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}

def values51 (φ : K →+* F) (α : K) (f : I → Series) (i : I) :=
  ∑' n, placeTerm φ (φ α) (f i) n

theorem hasValues51 (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (φ : K →+* F) (lt : ‖φ α‖ < 1) (i : I) :
    HasSum (placeTerm φ (φ α) (f i)) (values51 φ α f i) := by
  let a := Classical.choice (preparePrefix (sol i))
  obtain ⟨s,k,h⟩ := growthPrefixes hs a
  obtain ⟨u,l,g⟩ := growthTails (sol i) a
  have x := (convergePlace φ lt (f:=prefixAt hs a 1 1) ⟨s,k,h 1 1 one_pos⟩).of_norm
  have z := (convergePlace φ lt (f:=f i-prefixAt hs a 1 1) ⟨u,l,g 1 1 one_pos⟩).of_norm
  apply Summable.hasSum
  refine (z.add x).congr ?_
  intro n
  simp [placeTerm,sub_mul]

theorem canonical51 (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ∃ (a : ∀ i, PrefixData S (f i)) (s : Constants),
    ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L:ℝ)*ρ < -log ‖φ α‖/2 →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L:ℝ)*(A+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∃ M₁ : ℕ,
        Bound51 L φ (values51 φ α f) u k C (Available51 hs a d J M₁ c) := by
  have p := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr nz)
  let a := fun i => Classical.choice (preparePrefix (sol i))
  exact ⟨a,transfer51 hs sol li φ (neg_pos.mpr (log_neg p lt)) (by rw [neg_neg,exp_log p])
    (hasValues51 hs sol φ lt) a⟩
