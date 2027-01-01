import ArticleOne.I4ContactoMargin
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

def Available51 (hs : PrimeSet S) (a : ∀ i, PrefixData S (f i)) (d J M₀ : ℕ) (c : ℝ) (H : ℕ) :=
  ∃ M ≥ M₀, M^2 < H ∧ H ≤ 4^M ∧ ∃ E : List ℤ, (∀ j∈E,0≤j∧j≤H) ∧ E.Nodup ∧
    c*H ≤ ((M^2:ℕ):ℝ)*E.length ∧ Nonempty (Shifts f (sectionCut hs a H M) E d (J*H) (M^2))

def Bound51 (L : IntermediateField ℚ K) [NumberField L] (φ : K →+* F) (y : I → F)
    (u : ℕ) (k C : ℝ) (av : ℕ → Prop) :=
  ∀ H, av H → ∀ R : MvPolynomial I K, R ≠ 0 → R.totalDegree ≤ u →
  ∀ h : ℝ, 0 ≤ h → k*h ≤ H → IntegralHouse L R (exp h) →
    exp (-(C*H)) ≤ ‖eval₂Hom φ y R‖

theorem transfer51 (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) {r : ℝ} (pos : 0 < r)
    (norm : ‖φ α‖ = exp (-r)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L:ℝ)*ρ < r/2 →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L:ℝ)*(A+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∃ M₁ : ℕ, Bound51 L φ y u k C (Available51 hs a d J M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  obtain ⟨s,t⟩ := pointTransfer hs sol li φ lt vals a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext ρ pr gap
  obtain ⟨ctl,Z,eq,pz,all⟩ := t L sub
  refine ⟨priceRate Z ρ,add_nonneg (log_nonneg pz) pr,?_⟩
  intro d
  obtain ⟨J₀,M₀,j⟩ := all d
  refine ⟨J₀,?_⟩
  intro J hj u du c margin
  obtain ⟨k,C,pk,pc,m,budget⟩ := scaleBudgetOfMargin L ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k,C+1,pk,by linarith,M₀+m,?_⟩
  rintro H ⟨M,hm,gh,hi,E,ran,nd,density,⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b,rate⟩ := budget M (by omega) H gh hi E ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C+1 by linarith)) (Nat.cast_nonneg H)))) ((j J hj).2 M (by omega) H R b nz)

omit [CompleteSpace F] [Fintype I] in
theorem Bound51.local51 {L : IntermediateField ℚ K} [NumberField L] {φ : K →+* F}
    {u start : ℕ} {k C B β : ℝ} {av : ℕ → Prop} (bound : Bound51 L φ y u k C av)
    (pk : 1 ≤ k) (pc : 0 < C) (pb : 0 ≤ B) (pa : 0 ≤ β)
    (scales : ∀ m : ℕ, start ≤ m → ∃ H, av H ∧ 0 < H ∧
      (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^β)
    (R : MvPolynomial I K) (nz : R ≠ 0) (deg : R.totalDegree ≤ u)
    {h : ℝ} (house : IntegralHouse L R (exp h)) (hp : 0 < h) (l : log k+1 ≤ log h)
    (l' : log 2 ≤ log (log h)) (th : start ≤ ⌈log (k*h)⌉₊) :
    exp (-(C*k*exp 1*h*exp ((B*2^β)*(log (log h))^β))) ≤ ‖eval₂Hom φ y R‖ := by
  apply localMeasure pk pc.le pb hp l l' pa start th (fun x => ∃ H, av H ∧ (H:ℝ) = x)
  · intro m hm
    obtain ⟨H,v,ph,lo,hi⟩ := scales m hm
    exact ⟨H,⟨H,v,rfl⟩,by exact_mod_cast ph,lo,hi⟩
  rintro _ ⟨H,v,rfl⟩ big
  exact bound H v R nz deg h hp.le big house
