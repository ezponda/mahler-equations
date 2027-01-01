import WindowActualWordBounds

/-! The retained raw terms obey a common seed budget. The radius
threshold depends on the uniform conductor and filter caps. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N n : ℕ}
variable {P : WindowBoxTag S G I → Polynomial ℤ}
variable {data : ∀ p : Outer e m N, CappedOuter e p (windowBoxPositions S G a δ mesh)
    (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P}
variable (t : ActualWord data n)

theorem ActualWord.taylorBudget
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (large : 1 < L)
    (ρ C c : ℝ) (ρp : 0 ≤ ρ) (Cp : 0 < C) (cp : 1 ≤ c)
    (δp : 0 < δ) (C₁p : 0 < C₁) (many : 2 ≤ S.card)
    (F B : ℕ)
    (filters : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (i : copies m) (cs : (seedAt e t.1 i).conductor.primeFactors ⊆ S)
    (sm : (dilateAt e t.1 i).primeFactors ⊆ S)
    (conductor : (seedAt e t.1 i).conductor ≤ F)
    (cost : (F:ℝ)*C ≤ c)
    (interior : (F:ℝ)*B*C₁*L^((S.card:ℝ)*δ) ≤ L^(ρ/2))
    (output : (n:ℝ) ≤ C*L^(1+ρ)) :
    ((t.2.val.seed i:ℝ) ≤ c*L^(ρ+δ)) ∧
    (seedAt e t.1 i = .impulse ∨
      (∃ h ∈ windowBoxPositions S G a δ mesh,
       (seedAt e t.1 i).conductor*dilateAt e t.1 i ∣ windowBoxSize S a L δ mesh h) →
      t.2.val.seed i ≤ ⌊L^(ρ/2)⌋₊) := by
  have lp : 0 < L := zero_lt_one.trans large
  have half : (0:ℝ) ≤ ρ/2 := by positivity
  have one : (1:ℝ) ≤ L^(ρ/2) := Real.one_le_rpow large.le half
  have lift : L^(ρ/2) ≤ c*L^(ρ+δ) := by
    exact (Real.rpow_le_rpow_of_exponent_le large.le (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) cp)
  by_cases imp : seedAt e t.1 i = .impulse
  · rw [t.impulseSeed i imp,Nat.cast_one]
    exact ⟨one.trans lift,fun _ => (Nat.le_floor_iff (by positivity)).mpr (by simpa using one)⟩
  · by_cases inside : i ∈ (data t.1).inside
    · let j : (data t.1).inside := ⟨i,inside⟩
      have u := t.interiorSpeed cover large δp C₁p many j cs sm
      have cap := filters _ ((data t.1).valid j).1
      have le : ((seedAt e t.1 i).conductor:ℝ)*(P ((data t.1).cover j)).natDegree ≤
          (F:ℝ)*B := by exact_mod_cast Nat.mul_le_mul conductor cap
      have le' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le C₁p.le)
        (Real.rpow_nonneg lp.le ((S.card:ℝ)*δ))
      have bound := (u.trans le').trans interior
      exact ⟨bound.trans lift,fun _ => (Nat.le_floor_iff (by positivity)).mpr bound⟩
    · have le := t.exteriorSpeed cover large ρ C i inside imp cs sm output
      have cast : ((seedAt e t.1 i).conductor:ℝ) ≤ F := by exact_mod_cast conductor
      refine ⟨le.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right cast Cp.le).trans cost) (by positivity)),?_⟩
      intro h
      rcases h with impulse|fits
      · exact (imp impulse).elim
      · exact (inside (((data t.1).read i).mpr ⟨imp,fits⟩)).elim

/-- Fixed initial ray dilations contribute to the integer multiplier,
rather than changing the logarithmic direction. -/
theorem rayBudget (c L σ : ℝ) (cap a s : ℕ) (ap : 0 < a) (sp : 0 < s) (ac : a ≤ cap)
    (bound : (s:ℝ) ≤ c*L^σ) :
    0 < s*a ∧ ((s*a:ℕ):ℝ) ≤ ((cap:ℝ)*c)*L^σ := by
  refine ⟨Nat.mul_pos sp ap,?_⟩
  rw [Nat.cast_mul]
  have b : (a:ℝ) ≤ cap := by exact_mod_cast ac
  calc
    _ ≤ (c*L^σ)*cap := mul_le_mul bound b (Nat.cast_nonneg _) (by
      exact (Nat.cast_nonneg s).trans bound)
    _ = _ := by ring

end ArticleI.Manuscript.WindowRawArrays
