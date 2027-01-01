import ArticleOne.I4ContactoCut
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}

theorem transferR4 (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) (d : ℕ) :
    ∃ (ctl : CutControl hs a) (J₀ M₀ : ℕ), ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (y : I → F) (R : MvPolynomial I K)
        (s : CutScale φ α y R ctl d J H M),
        (∃ w : ScaleData φ α f y R d J H, w.p.rate J = s.p.rate J) ∧
        (R ≠ 0 → exp (-(s.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖) := by
  obtain ⟨L,fin,D,k,B,p,b,h⟩ := coefficientHouse hs sol a
  obtain ⟨u,C,bd⟩ := commonAtPlace φ hs a lt
  obtain ⟨J₀,ord⟩ := actualorder hs f sol li d
  refine ⟨⟨L,fin,D,k,B,p,b,h⟩,J₀,C*d+1,?_⟩
  intro J hj
  refine ⟨ord J hj,?_⟩
  intro M hm H y R s
  have pm : 0 < M := by omega
  obtain ⟨n,l,⟨r⟩⟩ := bd M H pm s.top
  have room : n*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
    calc
      _ = n*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ l
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨w,e⟩ := cutArithmetic s pm ⟨r.D,r.N,n,r.zero,r.degree,r.numerators,r.equation,room⟩
  refine ⟨⟨w.toScale,e⟩,?_⟩
  intro nz
  rw [← e]
  exact arithmeticTransfer (ord J hj) nz w
