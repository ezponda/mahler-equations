import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

noncomputable section
namespace II105
open PowerSeries Function

variable {K : Type*} [CommRing K]

def theta (f : PowerSeries K) : PowerSeries K := X * derivative f

theorem coeff_theta (f : PowerSeries K) (n : ℕ) :
    coeff n (theta f) = (n:K) * coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    rw [theta,coeff_succ_X_mul, coeff_derivative,Nat.cast_succ]
    ring

theorem coeff_theta_iterate (f : PowerSeries K) (j n : ℕ) :
    coeff n (theta^[j] f) = (n:K)^j * coeff n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', coeff_theta, ih,pow_succ]
    ring

theorem theta_leibniz (f g : PowerSeries K) : theta (f*g) = theta f*g+f*theta g := by
  simp [theta, Derivation.leibniz]
  ring

/-- Dilation is applied to an already differentiated formal series. -/
theorem theta_iterate_expand (f : PowerSeries K) (q : ℕ) (hq : q ≠ 0) (j : ℕ) :
    theta^[j] (expand q hq f) =
      C ((q:K)^j) * expand q hq (theta^[j] f) := by
  ext n
  rw [coeff_theta_iterate, coeff_C_mul]
  by_cases hn : q ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [coeff_expand_mul, coeff_expand_mul, coeff_theta_iterate, Nat.cast_mul,mul_pow]
    ring
  · rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_expand_of_not_dvd _ _ _ hn]
    simp

/-- Iterated Euler Leibniz with the child order i in the second factor. -/
theorem theta_iterate_mul (f g : PowerSeries K) (j : ℕ) :
    theta^[j] (f*g) =
      ∑ i ∈ Finset.range (j+1), C (j.choose i : K) * (theta^[j-i] f * theta^[i] g) := by
  ext n
  rw [coeff_theta_iterate, coeff_mul, Finset.mul_sum, map_sum]
  simp_rw [coeff_C_mul, coeff_mul, Finset.mul_sum, coeff_theta_iterate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hn := Finset.mem_antidiagonal.mp ha
  rw [← hn,Nat.cast_add,add_comm (a.1:K),add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two Hasse coefficients in already centered parameters. -/
def hassePair (r s : ℕ) (f : PowerSeries (PowerSeries (PowerSeries K))) : PowerSeries K :=
  coeff r (coeff s f)

theorem hassePair_mul (f g : PowerSeries (PowerSeries (PowerSeries K))) (r s : ℕ) :
    hassePair r s (f*g) =
      ∑ t ∈ Finset.antidiagonal s, ∑ u ∈ Finset.antidiagonal r,
        hassePair u.1 t.1 f * hassePair u.2 t.2 g := by
  unfold hassePair
  simp only [coeff_mul, map_sum]

def expandParameters (q : ℕ) (hq : q ≠ 0) :
    PowerSeries (PowerSeries (PowerSeries K)) →+* PowerSeries (PowerSeries (PowerSeries K)) :=
  PowerSeries.map (PowerSeries.map (expand (R := K) q hq).toRingHom)

@[simp] theorem hasse_expandParameters (q : ℕ) (hq : q ≠ 0) (r s : ℕ)
    (f : PowerSeries (PowerSeries (PowerSeries K))) :
    hassePair r s (expandParameters q hq f) = expand q hq (hassePair r s f) := by
  simp [hassePair,expandParameters,coeff_map]

private theorem theta_iterate_sum {I : Type*} (j : ℕ) (A : Finset I) (f : I → PowerSeries K) :
    theta^[j] (∑ i ∈ A, f i) = ∑ i ∈ A, theta^[j] (f i) := by
  ext n
  simp [coeff_theta_iterate, Finset.mul_sum]

/-- Formal mixed Euler–Hasse chain rule on a single branch, before evaluation. -/
theorem differentiateBranch (a f : PowerSeries (PowerSeries (PowerSeries K)))
    (r s j q : ℕ) (hq : q ≠ 0) :
    theta^[j] (hassePair r s (a * expandParameters q hq f)) =
      ∑ t ∈ Finset.antidiagonal s, ∑ u ∈ Finset.antidiagonal r,
        ∑ i ∈ Finset.range (j+1),
          C ((j.choose i : K)*(q:K)^i) *
            (theta^[j-i] (hassePair u.1 t.1 a) *
              expand q hq (theta^[i] (hassePair u.2 t.2 f))) := by
  simp only [hassePair_mul,theta_iterate_sum,hasse_expandParameters,theta_iterate_mul,
    theta_iterate_expand,map_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem theta_iterate_add (j : ℕ) (f g : PowerSeries K) :
    theta^[j] (f+g) = theta^[j] f + theta^[j] g := by
  ext n
  simp [coeff_theta_iterate,mul_add]

/-- Differentiated equation for an arbitrary finite collection of branches.
F and G are the Taylor series already centered in the two parameters. -/
theorem differentiateEquation {I : Type*} (letters : Finset I)
    (F G : PowerSeries (PowerSeries (PowerSeries K)))
    (a : I → PowerSeries (PowerSeries (PowerSeries K))) (q : I → ℕ)
    (hq : ∀ i, q i ≠ 0)
    (eq : F = G + ∑ d ∈ letters, a d * expandParameters (q d) (hq d) F)
    (r s j : ℕ) :
    theta^[j] (hassePair r s F) = theta^[j] (hassePair r s G) +
      ∑ d ∈ letters, ∑ t ∈ Finset.antidiagonal s, ∑ u ∈ Finset.antidiagonal r,
        ∑ i ∈ Finset.range (j+1),
          C ((j.choose i : K)*(q d:K)^i) *
            (theta^[j-i] (hassePair u.1 t.1 (a d)) *
              expand (q d) (hq d) (theta^[i] (hassePair u.2 t.2 F))) := by
  conv_lhs => rw [eq]
  rw [show hassePair r s (G + ∑ d ∈ letters, a d * expandParameters (q d) (hq d) F) =
      hassePair r s G + ∑ d ∈ letters, hassePair r s (a d * expandParameters (q d) (hq d) F) by
        simp [hassePair,map_add,map_sum]]
  rw [theta_iterate_add,theta_iterate_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => differentiateBranch (a d) F r s j (q d) (hq d)

end II105
