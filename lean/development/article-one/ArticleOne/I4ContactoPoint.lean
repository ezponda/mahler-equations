import ArticleOne.I4ContactoBudget
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

theorem pointTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ (ctl : CutControl hs a) (Z : ℝ), ctl.L = L ∧ 1 ≤ Z ∧
      ∀ d : ℕ, ∃ J₀ M₀ : ℕ, ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (R : MvPolynomial I K)
        (b : ScaleBudget L φ α y R ctl Z d J H M),
        R ≠ 0 → exp (-(b.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨s,h⟩ := fieldTransfer hs sol li φ lt a
  obtain ⟨u,k⟩ := prepareColumns hs φ lt a
  refine ⟨s ∪ u,?_⟩
  intro L inst sub
  obtain ⟨ctl,e,all⟩ := h L (fun _ m => sub (mem_union_left _ m))
  obtain ⟨Z,p,make⟩ := k L (fun _ m => sub (mem_union_right _ m))
  refine ⟨ctl,Z,e,p,?_⟩
  intro d
  obtain ⟨J₀,M₀,t⟩ := all d
  obtain ⟨m,cut⟩ := make d
  refine ⟨J₀,M₀+m+1,?_⟩
  intro J hj
  refine ⟨(t J hj).1,?_⟩
  intro M hm H R b nz
  obtain ⟨q⟩ := cut M (by omega) H b.gap b.top
  obtain ⟨w,r⟩ := makeHouseScale sol lt vals (by omega) p q b
  rw [← r]
  exact ((t J hj).2 M (by omega) H y R w).2 nz

theorem pointMeasure (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ (ctl : CutControl hs a) (Z : ℝ), ctl.L = L ∧ 1 ≤ Z ∧
      ∀ d : ℕ, ∃ J₀ M₀ : ℕ, ∀ J ≥ J₀,
      ∀ (test : MvPolynomial I K → Prop) (height : MvPolynomial I K → ℝ)
        (k C B β : ℝ) (start : ℕ) (available : ℕ → Prop),
      1 ≤ k → 0 ≤ C → 0 ≤ B → 0 ≤ β →
      (∀ m : ℕ, start ≤ m → ∃ H, available H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^β) →
      (∀ H, available H → ∀ R, test R → R ≠ 0 → k*height R ≤ H →
        ∃ M ≥ M₀, ∃ b : ScaleBudget L φ α y R ctl Z d J H M, b.p.rate J ≤ C) →
      ∀ R, test R → R ≠ 0 → 0 < height R → log k+1 ≤ log (height R) →
        log 2 ≤ log (log (height R)) → start ≤ ⌈log (k*height R)⌉₊ →
        exp (-(C*k*exp 1*height R*exp ((B*2^β)*(log (log (height R)))^β))) ≤
          ‖eval₂Hom φ y R‖ := by
  obtain ⟨s,h⟩ := pointTransfer hs sol li φ lt vals a
  refine ⟨s,?_⟩
  intro L inst sub
  obtain ⟨ctl,Z,e,p,all⟩ := h L sub
  refine ⟨ctl,Z,e,p,?_⟩
  intro d
  obtain ⟨J₀,M₀,t⟩ := all d
  refine ⟨J₀,M₀,?_⟩
  intro J hj test height k C B β start available kp cp bp ap scales make R tr nz hp l l' th
  apply localMeasure kp cp bp hp l l' ap start th (fun h => ∃ H, available H ∧ (H:ℝ) = h)
  · intro m hm
    obtain ⟨H,av,ph,lo,hi⟩ := scales m hm
    exact ⟨H,⟨H,av,rfl⟩,by exact_mod_cast ph,lo,hi⟩
  rintro _ ⟨H,av,rfl⟩ big
  obtain ⟨M,hm,b,rate⟩ := make H av R tr nz big
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg H))))
    ((t J hj).2 M hm H R b nz)
