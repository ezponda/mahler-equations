import Core.Return177
noncomputable section
namespace II178
open II105 II106 II107 II177 PowerSeries
variable {K I : Type} [Field K] [CharZero K] [Algebra K ℂ] {G : I → Type}

theorem evalScalar (t : Data 3 2 I G) (i : I) (g : G i) (x : K × K)
    (more : t.more i = ∅) (p : t.p i g = Polynomial.X)
    (a : t.a i g = 1) (b : t.b i g = 1)
    (f : PowerSeries K) (hf : scalar 2 3 1 (by decide) (weight t i x 1) (weight t i x 3) f)
    (α : K) (hz : ‖algebraMap K ℂ α‖ < 1) :
    value α f 1 0 = algebraMap K ℂ (α/(1-α)) +
      algebraMap K ℂ ((weight t i x 1).eval α)*value (α^2) f 1 0 +
      algebraMap K ℂ ((weight t i x 3).eval α)*value (α^6) f 1 0 := by
  obtain ⟨F,sol,_⟩ := II107.unique t i x g (by decide)
  have s := ofSolves t i g x (by decide) more p a F sol
  rw [b] at s
  have eq := scalar_unique _ _ _ _ _ _ _ _ hf s
  have ex (d : ℕ) (hd : d ≠ 0) : atVal (algebraMap K ℂ α) (expand d hd f)
      (value (α^d) f 1 0) := by
    apply atVal.expandAt
    constructor
    · rw [eq]
      exact converges t i x g F sol (by decide) 0 0 0
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hd)
    · simp [value,ev,term]
  have source : atVal (algebraMap K ℂ α) (X * ((1-X)^1)⁻¹ : PowerSeries K)
      (algebraMap K ℂ (α/(1-α))) := by
    simpa [input,liftP,a,b,p,mul_comm] using atInput t i g α hz 0
  have e := (source.add (((atVal.poly α (weight t i x 1)).mul (ex 2 (by decide))).add
    ((atVal.poly α (weight t i x 3)).mul (ex 6 (by decide))))).2
  rw [add_assoc]
  have v : value α f 1 0 = ev (algebraMap K ℂ α) f := by simp [value,ev,term]
  rw [v]
  exact (congrArg (ev (algebraMap K ℂ α)) hf.2).trans e

end II178
