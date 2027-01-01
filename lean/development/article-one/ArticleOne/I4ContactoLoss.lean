import ArticleOne.I4ContactoCoefficients
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {H G N m D : ℕ}
variable {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]
variable {p : LocalCosts H G} {φ : K →+* F} {B : ℝ} {c : K}

theorem firstFromHouse (ext : Extension φ L p.η)
    (degree : (Fintype.card (L →ₐ[ℚ] ℂ):ℝ) = p.e)
    (pd : 0 < D) (b : 2 ≤ B) (nc : c ≠ 0)
    (data : ∃ x : L, (x:K) = (D:K)^m*c ∧ IsIntegral ℤ x ∧
      ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ N*(exp (p.ρ*G)*((D:ℝ)*B)^m))
    (loss : m*log D+(p.e-p.η)*(log (N+1:ℝ)+m*log ((D:ℝ)*B)) ≤ p.err) :
    Nonempty (NormData p (φ c)) := by
  obtain ⟨x,e,i,h⟩ := data
  have pb : 0 < B := by linarith
  apply houseData p φ ext degree c nc _ (pow_ne_zero m (Nat.cast_ne_zero.mpr pd.ne'))
    x e i _ _ loss
  · rw [map_pow,map_natCast,norm_pow,exp_nat_mul,exp_log (by positivity)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have aux (n : ℕ) : ‖(n:F)‖ ≤ (n:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,Nat.cast_succ]
        exact (norm_add_le _ _).trans (add_le_add ih (norm_one.le))
    exact aux _
  intro σ
  apply (h σ).trans
  rw [exp_add,exp_add,exp_nat_mul,exp_log (by positivity),exp_log (by positivity)]
  have l := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ N+1 by linarith)
    (show 0 ≤ exp (p.ρ*G)*((D:ℝ)*B)^m by positivity)
  linarith

theorem upperFromHouse (ext : Extension φ L p.η) (pd : 0 < D) (b : 2 ≤ B)
    (data : ∃ x : L, (x:K) = (D:K)^m*c ∧ IsIntegral ℤ x ∧
      ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ N*(exp (p.ρ*G)*((D:ℝ)*B)^m)) :
    ‖φ c‖ ≤ (N+1:ℝ)*((D:ℝ)*B)^m*exp (p.η*p.ρ*G) := by
  obtain ⟨x,e,i,h⟩ := data
  have pb : 0 < B := by linarith
  have eq : ‖φ (x:K)‖ = ‖(D:F)‖^m*‖φ c‖ := by rw [e,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  rcases p.place with z|z
  · have l := ext.finite z _ (i.map L.val)
    change ‖φ (x:K)‖ ≤ 1 at l
    rw [eq] at l
    have d := pow_le_pow_left₀ (by positivity) (ext.integers z D pd) m
    have q := (mul_le_mul_of_nonneg_right d (norm_nonneg (φ c))).trans l
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at q
    rw [z,zero_mul,zero_mul,exp_zero,mul_one]
    apply q.trans
    have u : (D:ℝ) ≤ D*B := by nlinarith
    exact (pow_le_pow_left₀ (by positivity) u m).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have dn := ext.arch z (D:L)
  change ‖φ (L.val (D:L))‖ = _ at dn
  rw [map_natCast,map_natCast,map_natCast,Complex.norm_natCast] at dn
  have sp := h ext.σ
  rw [← ext.arch z x,eq,dn] at sp
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast pd
  have a := (le_mul_of_one_le_left (norm_nonneg (φ c)) (one_le_pow₀ (n:=m) d1))
  rw [z,one_mul]
  linarith [show 0 ≤ exp (p.ρ*G)*((D:ℝ)*B)^m by positivity]
