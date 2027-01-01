import ArticleOne.I4DescensoCeiling
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget Q : ℕ} {ρ δ m η : ℝ}
  {N K₀ F f : ℕ} [NeZero N] [NeZero f] {M : Mesh S J Q δ ρ m}
  {cat : Catalogue S budget (boxes S J)}

abbrev Samples (N K₀ : ℕ) := (ZMod N)ˣ → Fin (K₀+1) → ℂ

inductive SampleSum (G : Nodes M cat I N K₀ F) (i : (chosenSeeds f).I)
    (k : Fin (K₀+1)) : Samples N K₀ → ℂ → Prop
  | zero : SampleSum G i k 0 0
  | add {x y A B} : SampleSum G i k x A → SampleSum G i k y B → SampleSum G i k (x+y) (A+B)
  | direct (i' : (chosenSeeds f).I) (k' : Fin (K₀+1)) (A : ℂ) :
      SampleSum G i k (fun a j => A * component (periodicSeed f k'.val ((chosenSeeds f).v i')) (G.u a j))
        (if i' = i ∧ k' = k then A else 0)
  | lower {g : ℕ} [NeZero g] (hg : g ∣ N) (v : (ZMod g)ˣ → K) (k' : Fin (K₀+1))
      (b c : ℕ) (A : ℂ) (room : ∀ a j, c < b*G.u a j)
      (le : g ≤ f) (why : g < f ∨ ∃ p : ℕ, 1 < p ∧ p ∣ g ∧ p ∣ b) :
      SampleSum G i k (fun a j => A * component (periodicSeed g k'.val v) (b*G.u a j-c)) 0

theorem recoverSamples (G : Nodes M cat I N K₀ F) (hf : f ∣ N)
    (i : (chosenSeeds f).I) (k : Fin (K₀+1)) :
    ∃ l : Samples N K₀, ∀ x A, SampleSum G i k x A → ∑ a, ∑ j, l a j * x a j = A := by
  obtain ⟨l,hit,drop⟩ := G.project hf i k
  refine ⟨l,?_⟩
  intro x A hx
  induction hx with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [Pi.add_apply,mul_add,sum_add_distrib,h₁,h₂]
  | direct i' k' A => exact hit i' k' A
  | lower hg v k' b c A room le why => exact drop hg v k' b c A room le why

def Nodes.read (G : Nodes M cat I N K₀ F) (L : Columns S I) (r : I) : Samples N K₀ :=
  fun a j => (coeff (G.u a j*Q) (M.filterSide cat true * M.plus L r) : ℚ)

open MvPolynomial in
theorem readGradient [Fintype I] (G : Nodes M cat I N K₀ F) (hf : f ∣ N)
    (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (L : Columns S I) (P : MP I) (c : I → ℚ)
    (formula : ∀ r, pderiv r P ≠ 0 → SampleSum G i k (G.read L r) (c r))
    (active : gradient c P ≠ 0) :
    ∃ a j, gradient (fun r => PowerSeries.coeff (G.u a j*Q)
      (M.filterSide cat true * M.plus L r)) P ≠ 0 := by
  obtain ⟨l,hit⟩ := recoverSamples G hf i k
  by_contra! vanish
  apply active
  ext d
  change (gradient c P).coeff d = (0:ℚ)
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_zero]
  have point (a j) : ∑ r, G.read L r a j * ((pderiv r P).coeff d : ℂ) = 0 := by
    have e := congrArg (fun R : MP I => (R.coeff d : ℂ)) (vanish a j)
    simpa [gradient,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Nodes.read] using e
  have eq : ∑ a, ∑ j, l a j * (∑ r, G.read L r a j * ((pderiv r P).coeff d : ℂ)) = 0 := by
    simp [point]
  simp only [Finset.mul_sum,← mul_assoc] at eq
  conv_lhs at eq =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm] at eq
  simp only [gradient,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  refine Eq.trans (sum_congr rfl ?_) eq
  intro r _
  by_cases zero : pderiv r P = 0
  · simp [zero]
  rw [← hit _ _ (formula r zero),sum_mul]
  simp only [sum_mul]
end
end I4Descenso
