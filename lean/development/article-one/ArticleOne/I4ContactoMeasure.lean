import ArticleOne.I4ContactoQuantitative
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {φ : K →+* F} {α : K} {f : I → Series} {y : I → F} {S : Alphabet}

def ScaleSupply (φ : K →+* F) (α : K) (f : I → Series) (y : I → F)
    (test : MvPolynomial I K → Prop) (height : MvPolynomial I K → ℝ)
    (d J : ℕ) (available : ℕ → Prop) (k C : ℝ) :=
  ∀ H, available H → ∀ R, test R → R ≠ 0 → k*height R ≤ H →
    ∃ s : ScaleData φ α f y R d J H, s.p.rate J ≤ C

theorem quantitativeTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (d : ℕ) :
    ∃ J₀, ∀ J ≥ J₀, ∀ (test : MvPolynomial I K → Prop) height available k C,
      ScaleSupply φ α f y test height d J available k C →
      ∀ H, available H → ∀ R, test R → R ≠ 0 → k*height R ≤ H →
        exp (-(C*H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨J₀,ord⟩ := actualorder hs f sol li d
  refine ⟨J₀,?_⟩
  intro J hj test height available k C make H h R t nz large
  obtain ⟨s,r⟩ := make H h R t nz large
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg H))))
    (oneScale (ord J hj) nz s)

theorem measureFromSupply {d J M₀ : ℕ} (ord : GapOrder f d J)
    {test : MvPolynomial I K → Prop} {height : MvPolynomial I K → ℝ}
    {available : ℕ → Prop} {k C B a : ℝ}
    (make : ScaleSupply φ α f y test height d J available k C)
    (kp : 1 ≤ k) (cp : 0 ≤ C) (bp : 0 ≤ B) (ap : 0 ≤ a)
    (scales : ∀ M : ℕ, M₀ ≤ M → ∃ H, available H ∧ 0 < H ∧
      (M:ℝ) ≤ log H ∧ log H ≤ M+B*(log M)^a)
    (R : MvPolynomial I K) (t : test R) (nz : R ≠ 0)
    (hp : 0 < height R) (large : log k+1 ≤ log (height R))
    (large' : log 2 ≤ log (log (height R))) (threshold : M₀ ≤ ⌈log (k*height R)⌉₊) :
    exp (-(C*k*exp 1*height R*exp ((B*2^a)*(log (log (height R)))^a))) ≤
      ‖eval₂Hom φ y R‖ := by
  apply localMeasure kp cp bp hp large large' ap M₀ threshold
    (fun h => ∃ H, available H ∧ (H:ℝ) = h)
  · intro M hm
    obtain ⟨H,h,p,l,u⟩ := scales M hm
    exact ⟨H,⟨H,h,rfl⟩,by exact_mod_cast p,l,u⟩
  rintro _ ⟨H,h,rfl⟩ l
  obtain ⟨s,r⟩ := make H h R t nz l
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg H))))
    (oneScale ord nz s)
