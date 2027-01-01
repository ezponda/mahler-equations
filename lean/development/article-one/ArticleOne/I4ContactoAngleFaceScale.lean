import ArticleOne.I4ContactoAngleFaceTests
import ArticleOne.I4ContactoAngleSupply
open ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def faceHeight (q m M P e : ℕ) : ℝ :=
  (q:ℝ)^m/(M:ℝ)^P*(M:ℝ)^e

def edgeDivisor (p q m : ℕ) (D : Finset ℕ) (loss : ℝ) (s : ℕ) : Prop :=
  (∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ (m:ℝ)*log q ≤ u*log p+v*log q+loss) ∨
    (∀ i ∈ D, p^i ∣ s)

theorem initialNat {M C : ℕ} (pM : 0 < M) {θ : ℝ}
    (h : admissible ⌊exp (3*((C:ℝ)*log M))⌋₊ (exp (-40*((C:ℝ)*log M))) θ) :
    admissible (M^(3*C)) (1/(M:ℝ)^(40*C)) θ := by
  have p : 0 < (M:ℝ) := Nat.cast_pos.mpr pM
  have k : exp (3*((C:ℝ)*log M)) = (M^(3*C):ℕ) := by
    rw [show 3*((C:ℝ)*log M) = ((3*C:ℕ):ℝ)*log M by push_cast;ring,
      exp_nat_mul,exp_log p,Nat.cast_pow]
  have e : exp (-40*((C:ℝ)*log M)) = 1/(M:ℝ)^(40*C) := by
    rw [show -40*((C:ℝ)*log M) = -(((40*C:ℕ):ℝ)*log M) by push_cast;ring,
      exp_neg,exp_nat_mul,exp_log p,one_div]
  simpa only [k,e,Nat.floor_natCast] using h

theorem faceHeightPos {q m M P e : ℕ} (hq : 0 < q) (hM : 0 < M) :
    0 < faceHeight q m M P e := by unfold faceHeight; positivity

theorem faceHeightLog {q m M P e : ℕ} (hq : 0 < q) (hM : 0 < M) :
    log (faceHeight q m M P e) = m*log q - P*log M + e*log M := by
  unfold faceHeight
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_pow,log_pow]

theorem referenceRoom (s : ℕ) : ∀ᶠ M : ℕ in atTop, (s+1:ℝ)*log M ≤ M := by
  have h := isLittleO_log_id_atTop.bound (show 0 < (s+1:ℝ)⁻¹ by positivity)
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h
  filter_upwards [he,eventually_ge_atTop (1:ℕ)] with M z m
  have q : 1 ≤ (M:ℝ) := by exact_mod_cast m
  have a : (0:ℝ) < s+1 := by positivity
  change ‖log (M:ℝ)‖ ≤ (s+1:ℝ)⁻¹ * ‖(M:ℝ)‖ at z
  rw [Real.norm_of_nonneg (log_nonneg q),Real.norm_of_nonneg (Nat.cast_nonneg _),← div_eq_inv_mul] at z
  exact mul_comm (log (M:ℝ)) _ ▸ (le_div_iff₀ a).mp z

theorem faceNormalRoom {q m M P s : ℕ} (hq : 0 < q) (hM : 0 < M)
    (lo : (M:ℝ)+(P:ℝ)*log M ≤ m*log q) (room : (s+1:ℝ)*log M ≤ M) :
    1 ≤ faceHeight q m M P 0/(M:ℝ)^(s+1) := by
  have h : (0:ℝ) < (M:ℝ)^(s+1) := by positivity
  apply (le_div_iff₀ h).mpr
  rw [one_mul]
  apply (log_le_log_iff h (faceHeightPos hq hM)).mp
  rw [log_pow,faceHeightLog hq hM,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero]
  linarith
