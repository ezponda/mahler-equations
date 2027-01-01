import ArticleOne.I4ContactoCoverDivisors
open ArticleI ArticleI.Manuscript Real Filter Topology Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι] {r ε : ℝ}

def mass (b : S → ℝ) := ∑ p, b p

lemma floorLoss (hs : PrimeSet S) (b : S → ℝ) (r : ℝ) (M : ℕ) :
    r^2*mass b*M ≤ log (index S (powers b r M)) + ∑ p : S, log (p.val:ℝ) := by
  rw [mass,mul_sum,sum_mul,logProduct hs,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h := (div_lt_iff₀ (primeLog hs p)).mp (Nat.lt_floor_add_one (r^2*b p*M/log (p.val:ℝ)))
  rw [add_mul,one_mul] at h
  exact h.le

lemma powerRoom (hs : PrimeSet S) (b : S → ℝ) (bp : 0 < mass b)
    (pr : 0 < r) (lt : r < 1) (ep : 0 < ε) (L : ℝ) (d J : ℕ) :
    ∀ᶠ M : ℕ in atTop,
      (∀ Y : ℝ, index S (powers b r M) ≤ Y → L ≤ Y ∧ ((M^2:ℕ):ℝ) ≤ Y^ε) ∧
      ∀ Y : ℝ, 0 < Y → Y ≤ 2*(d:ℝ)*J*level M → Y^(r^3*mass b) ≤ index S (powers b r M) := by
  let c := r^2*mass b
  let A := ∑ p : S, log (p.val:ℝ)
  let B := 2*(d:ℝ)*J+1
  have pc : 0 < c := by unfold c;positivity
  have slack : 0 < c-r^3*mass b := by
    rw [show c-r^3*mass b=c*(1-r) by unfold c;ring]
    exact mul_pos pc (by linarith)
  filter_upwards [linearLarge pc (L+A),linearLarge (half_pos pc) A,
    logSmall (mul_pos ep (half_pos pc)) 2,linearLarge slack (r^3*mass b*(log B+1)+A),
    eventually_gt_atTop 0] with M big mid small room pm
  have bound : c*M ≤ log (index S (powers b r M))+A := floorLoss hs b r M
  have pi : 0 < (index S (powers b r M):ℝ) := by exact_mod_cast indexPos hs _
  constructor
  · intro Y y
    have py := pi.trans_le y
    have h := log_le_log pi y
    refine ⟨by linarith [log_le_sub_one_of_pos py],?_⟩
    rw [Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow py]
    push_cast at small ⊢
    nlinarith only [small,mul_le_mul_of_nonneg_left (show c/2*M ≤ log Y by linarith) ep.le]
  intro Y py y
  have ph : 0 < (level M:ℝ) := by exact_mod_cast (levelBounds M).1
  have pb : 0 < B := by unfold B;positivity
  have h := log_le_log py (show Y ≤ B*level M by unfold B;linarith)
  rw [log_mul pb.ne' ph.ne'] at h
  rw [← log_le_log_iff (by positivity) pi,log_rpow py]
  have z : log Y ≤ M+(log B+1) := by linarith [(levelBounds M).2.2.2]
  nlinarith only [bound,room,mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ r^3*mass b)]
