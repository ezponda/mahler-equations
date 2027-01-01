import ArticleOne.I4ContactoInteger
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}

theorem basisTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (d : ℕ) :
    ∃ (ctl : CutControl hs a) (J₀ M₀ : ℕ), ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (y : I → F) (R : MvPolynomial I K)
        (s : BasisScale φ α y R ctl d J H M),
        (∃ w : ScaleData φ α f y R d J H, w.p.rate J = s.p.rate J) ∧
        (R ≠ 0 → exp (-(s.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖) := by
  obtain ⟨ctl,J₀,M₀,h⟩ := transferR4 hs sol li φ lt a d
  exact ⟨ctl,J₀,M₀,fun J hj => ⟨(h J hj).1,fun M hm H y R s =>
    (h J hj).2 M hm H y R s.cut⟩⟩

theorem basisLocal (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (d : ℕ) :
    ∃ (ctl : CutControl hs a) (J₀ M₀ : ℕ), ∀ J ≥ J₀,
      ∀ (test : MvPolynomial I K → Prop) (height : MvPolynomial I K → ℝ)
        (y : I → F) (k C B β : ℝ) (start : ℕ) (available : ℕ → Prop),
      1 ≤ k → 0 ≤ C → 0 ≤ B → 0 ≤ β →
      (∀ m : ℕ, start ≤ m → ∃ H, available H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^β) →
      (∀ H, available H → ∀ R, test R → R ≠ 0 → k*height R ≤ H →
        ∃ M ≥ M₀, ∃ s : BasisScale φ α y R ctl d J H M, s.p.rate J ≤ C) →
      ∀ R, test R → R ≠ 0 → 0 < height R → log k+1 ≤ log (height R) →
        log 2 ≤ log (log (height R)) → start ≤ ⌈log (k*height R)⌉₊ →
        exp (-(C*k*exp 1*height R*exp ((B*2^β)*(log (log (height R)))^β))) ≤
          ‖eval₂Hom φ y R‖ := by
  obtain ⟨ctl,J₀,M₀,h⟩ := basisTransfer hs sol li φ lt a d
  refine ⟨ctl,J₀,M₀,?_⟩
  intro J hj test height y k C B β start available kp cp bp ap scales make
  obtain ⟨ord,bd⟩ := h J hj
  have supply : ScaleSupply φ α f y test height d J available k C := by
    intro H av R t nz big
    obtain ⟨M,hm,s,rate⟩ := make H av R t nz big
    obtain ⟨w,e⟩ := (bd M hm H y R s).1
    exact ⟨w,e.trans_le rate⟩
  exact measureFromSupply ord supply kp cp bp ap scales
