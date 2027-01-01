import Core.Apps204
noncomputable section
namespace II214
open II105 II106 II107 II177 II178 PowerSeries
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
def D (f : PowerSeries K) (z : K) := value z f 1 1
def source (z : K) :=
  let p := diff ((Polynomial.X,1-Polynomial.X) : Polynomial K × Polynomial K)
  algebraMap K ℂ (p.1.eval z / p.2.eval z)
set_option maxHeartbeats 1000000 in
theorem jet (f : PowerSeries K) (hf : Eqn f) (z : K) (hz : ‖algebraMap K ℂ z‖ < 1) :
    D f z = source z + (algebraMap K ℂ (224/79*z)*V f (z^2) +
      2*algebraMap K ℂ (a z)*D f (z^2) +
      (algebraMap K ℂ z*V f (z^6) + 6*algebraMap K ℂ (b z)*D f (z^6))) := by
  obtain ⟨F,sol,_⟩ := II107.unique coupled () (node K) () (by decide)
  have s := ofSolves coupled () () (node K) (by decide) rfl rfl rfl F sol
  rw [short,long] at s
  have eq := scalar_unique _ _ _ _ _ _ _ _ hf s
  have ex (d : ℕ) (hd : d ≠ 0) (i : ℕ) : atVal ((algebraMap K ℂ z)^d)
      (theta^[i] f) (value (z^d) f 1 i) := by
    constructor
    · rw [eq]
      exact converges coupled _ _ _ _ sol (by decide) i 0 0
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hd)
    · simp [value,ev,term]
  have src : atVal (algebraMap K ℂ z) (theta^[1] (X * ((1-X)^1)⁻¹ : PowerSeries K))
      (source z) := by
    simpa [source,input,liftP,coupled,exampleData,mul_comm] using atInput coupled () () z hz 1
  have e := (src.add ((valProduct z (1+Polynomial.C (224/79)*Polynomial.X) 1 2
      (by decide) f _ (ex 2 (by decide))).add (valProduct z (1+Polynomial.X) 1 6
      (by decide) f _ (ex 6 (by decide))))).2
  rw [← thetaAdd,← thetaAdd,← hf.2] at e
  have v : D f z = ev (algebraMap K ℂ z) (theta^[1] f) := by simp [D,value,ev,term]
  rw [v,e]
  norm_num [Finset.sum_range_succ,map_ofNat,D,V,euler,a,b]

def known (z : K) (x y dx dy : ℂ) : ℂ :=
  let m := algebraMap K ℂ
  source z + (m (224/79*z)*(m (z^2/(1-z^2))+m (a (z^2))*x) +
    2*m (a z)*(source (z^2)+m (224/79*z^2)*x+2*m (a (z^2))*dx) +
    (m z*(m (z^6/(1-z^6))+m (b (z^6))*y) +
    6*m (b z)*(source (z^6)+m (z^6)*y+6*m (b (z^6))*dy)))
set_option maxHeartbeats 2000000 in
theorem recover [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] (f : PowerSeries K) (hf : Eqn f) (z : K) (hz : ‖algebraMap K ℂ z‖ < 1)
    (e : z = -1/2) :
    V f (z^12) = (known z (V f (z^4)) (V f (z^36)) (D f (z^4)) (D f (z^36)) - D f z)
      * (316/749) := by
  have h (n : ℕ) (p : n ≠ 0) : ‖algebraMap K ℂ (z^n)‖ < 1 := by
    rw [map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz p
  rw [jet f hf z hz,step f hf _ (h 2 (by decide)),step f hf _ (h 6 (by decide)),
    jet f hf _ (h 2 (by decide)),jet f hf _ (h 6 (by decide))]
  simp only [← pow_mul,known,a,b,map_add,map_mul,map_one,map_div₀,map_pow,map_ofNat]
  have ez : algebraMap K ℂ z = -1/2 := by rw [e,map_div₀,map_neg,map_one,map_ofNat]
  rw [ez]
  norm_num
  <;> ring
end II214
