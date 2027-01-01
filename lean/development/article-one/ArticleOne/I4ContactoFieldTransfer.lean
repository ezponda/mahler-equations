import ArticleOne.I4ContactoFixedField
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}

theorem fieldTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ ctl : CutControl hs a, ctl.L = L ∧ ∀ d : ℕ, ∃ J₀ M₀ : ℕ, ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (y : I → F) (R : MvPolynomial I K)
        (b : HouseScale L φ α y R ctl d J H M),
        (∃ w : ScaleData φ α f y R d J H, w.p.rate J = b.p.rate J) ∧
        (R ≠ 0 → exp (-(b.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖) := by
  obtain ⟨u,C,bd⟩ := commonAtPlace φ hs a lt
  obtain ⟨v,pick⟩ := chooseControl hs sol a
  refine ⟨insert α (u ∪ v),?_⟩
  intro L inst sub
  obtain ⟨ctl,eq⟩ := pick L (fun _ h => sub (mem_insert_of_mem (mem_union_right _ h)))
  refine ⟨ctl,eq,?_⟩
  intro d
  obtain ⟨J₀,ord⟩ := actualorder hs f sol li d
  refine ⟨J₀,C*d+1,?_⟩
  intro J hj
  refine ⟨ord J hj,?_⟩
  intro M hm H y R b
  have pm : 0 < M := by omega
  obtain ⟨n,l,⟨r⟩⟩ := bd M H pm b.top
  have room : n*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
    calc
      _ = n*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ l
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨w,e⟩ := fromHouses L b
  obtain ⟨z,g⟩ := cutArithmetic w.cut pm ⟨r.D,r.N,n,r.zero,r.degree,r.numerators,r.equation,room⟩
  have rate : z.p.rate J = b.p.rate J := g.trans e
  refine ⟨⟨z.toScale,rate⟩,?_⟩
  intro nz
  rw [← rate]
  exact arithmeticTransfer (ord J hj) nz z
