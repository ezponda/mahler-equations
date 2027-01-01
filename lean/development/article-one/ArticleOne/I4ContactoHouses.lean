import ArticleOne.I4ContactoHouseScale
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}
variable (L : IntermediateField ℚ K) [NumberField L]

theorem houseTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (d : ℕ) :
    ∃ (ctl : CutControl hs a) (J₀ M₀ : ℕ), ∀ J ≥ J₀,
      ∀ M ≥ M₀, ∀ (H : ℕ) (y : I → F) (R : MvPolynomial I K)
        (s : HouseScale L φ α y R ctl d J H M),
        R ≠ 0 → exp (-(s.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨ctl,J₀,M₀,h⟩ := basisTransfer hs sol li φ lt a d
  refine ⟨ctl,J₀,M₀,?_⟩
  intro J hj M hm H y R s nz
  obtain ⟨w,e⟩ := fromHouses L s
  rw [← e]
  exact ((h J hj).2 M hm H y R w).2 nz
theorem houseLocal (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (d : ℕ) :
    ∃ (ctl : CutControl hs a) (J₀ M₀ : ℕ), ∀ J ≥ J₀,
      ∀ (test : MvPolynomial I K → Prop) (height : MvPolynomial I K → ℝ)
        (y : I → F) (k C B β : ℝ) (start : ℕ) (available : ℕ → Prop),
      1 ≤ k → 0 ≤ C → 0 ≤ B → 0 ≤ β →
      (∀ m : ℕ, start ≤ m → ∃ H, available H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^β) →
      (∀ H, available H → ∀ R, test R → R ≠ 0 → k*height R ≤ H →
        ∃ M ≥ M₀, ∃ s : HouseScale L φ α y R ctl d J H M, s.p.rate J ≤ C) →
      ∀ R, test R → R ≠ 0 → 0 < height R → log k+1 ≤ log (height R) →
        log 2 ≤ log (log (height R)) → start ≤ ⌈log (k*height R)⌉₊ →
        exp (-(C*k*exp 1*height R*exp ((B*2^β)*(log (log (height R)))^β))) ≤
          ‖eval₂Hom φ y R‖ := by
  obtain ⟨ctl,J₀,M₀,h⟩ := basisLocal hs sol li φ lt a d
  refine ⟨ctl,J₀,M₀,?_⟩
  intro J hj test height y k C B β start available kp cp bp ap scales make
  apply h J hj test height y k C B β start available kp cp bp ap scales
  intro H av R t nz big
  obtain ⟨M,hm,s,rate⟩ := make H av R t nz big
  obtain ⟨w,e⟩ := fromHouses L s
  exact ⟨M,hm,w,e.trans_le rate⟩
