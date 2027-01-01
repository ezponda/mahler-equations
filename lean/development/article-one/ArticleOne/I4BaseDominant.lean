import ArticleOne.I4BaseDomination
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {κ b c : ℝ} {w m N : ℕ}

theorem dominant {α Z : ℂ} {z : ℕ → ℂ} (kp : 0 < κ) (bk : b ≤ κ/2) (ck : c ≤ κ/2)
    (mn : 16*(m:ℝ) ≤ N) (np : 0 < N) (wn : w ≤ N/2)
    (eq : ‖α‖ = exp (-κ))
    (near : 4*(1-‖α‖)⁻¹ ≤ exp ((κ-b-c)*m))
    (far : 4*(1-exp (-(3*κ/4)))⁻¹ ≤ exp ((κ/8)*m))
    (sum : HasSum (fun i => z i * α^i) Z)
    (isol : ∀ i < w+m, i ≠ w → z i = 0)
    (low : exp (-(b*m)) ≤ ‖z w‖)
    (up : ∀ i ≤ N, ‖z i‖ ≤ exp (c*m))
    (tail : ∀ i > N, ‖z i‖ ≤ exp (c*m*i/N)) :
    ‖z w‖*‖α‖^w/2 ≤ ‖Z‖ ∧ exp (-((κ+1)*N)) ≤ ‖Z‖ := by
  let r := exp (-(3*κ/4))
  have a : ‖α‖ < 1 := eq.trans_lt (exp_lt_one_iff.mpr (by linarith))
  have f : ∀ i > N, ‖z i * α^i‖ ≤ r^i :=
    fun i h => farPoint kp ck mn eq h np (tail i h)
  have t := firstCoeff z α Z sum isol (exp_pos _).le a (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(3*κ/4) < 0)) up f
  have x := nearDom (w := w) _ eq near
  have y := farDom kp bk mn wn _ _ eq rfl far
  have d := mul_le_mul_of_nonneg_right low (pow_nonneg (norm_nonneg α) w)
  have u : ‖z w‖*‖α‖^w/2 ≤ ‖Z‖ := by linarith only [x,y,t,d]
  exact ⟨u,(finalLoss kp bk mn wn np _ eq).trans ((div_le_div_of_nonneg_right d (by norm_num)).trans u)⟩

variable {K J I : Type} [Field K] [NumberField K] [Fintype J] [Fintype I] {S : Alphabet}
    {B : J → MvPowerSeries S K} {d H q : ℕ} {ε δ : ℝ} {P : SectionBasis B m d}
    {t : I → ℕ} {e : I → Fin P.R →₀ ℕ} {z : I → ℤ}

def evaluation (P : SectionBasis B m d) (H : ℕ) (τ : K →+* ℂ) (α : K)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) :=
  plug (value (cols P) (lowerCut H m) τ α) (τ α) t e (fun j => (z j:ℂ))

theorem Box.main (f : Box P H q ε t e z) (hs : PrimeSet S) (ct : Holds P H q δ)
    {G : ℝ} {τ : K →+* ℂ} {α : K} {β : J → K}
    (ev : Evaluated P (lowerCut H m) τ α β G)
    {a : ℕ} {C : ℝ} (ap : 0 < a) (cp : 0 ≤ C) (v : Prices C a B)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (be : b = (nEmb K:ℝ)*(3*ε/2)) (ce : c = 3*ε/2)
    (bk : b ≤ κ/2) (ck : c ≤ κ/2)
    (near : 4*(1-‖τ α‖)⁻¹ ≤ exp ((κ-b-c)*m))
    (far : 4*(1-exp (-(3*κ/4)))⁻¹ ≤ exp ((κ/8)*m))
    (lim : N = limit H m δ) (np : 0 < N) (mn : 16*(m:ℝ) ≤ N)
    (cost : ∀ i ≥ N, overhead C H P.R q i ≤ ε/2*m*i/N) :
    exp (-((κ+1)*N)) ≤ ‖evaluation P H τ α t e z‖ := by
  obtain ⟨w,wn,nz,_,iso⟩ := f.order hs ct τ
  rw [← lim] at wn
  have g := cost N le_rfl
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr np.ne')] at g
  have pt := f.point ap cp v g τ
  have h : ε*m+ε/2*m = c*m := by rw [ce]; ring
  have low := (pt w (by omega)).2 nz
  apply (dominant kp bk ck mn np wn eq near far (evaluated ev t e z) iso _ _ _).2
  · apply le_trans _ low
    apply exp_le_exp.mpr
    rw [be]
    nlinarith only [mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) m)]
  · intro i hi
    rw [← h]
    exact (pt i hi).1
  · intro i hi
    apply ((f.point ap cp v (cost i hi.le) τ i le_rfl).1).trans
    apply exp_le_exp.mpr
    rw [← h,add_mul,add_div]
    exact add_le_add (by
      rw [le_div_iff₀ (Nat.cast_pos.mpr np)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by positivity)) le_rfl
end I4Base.First
