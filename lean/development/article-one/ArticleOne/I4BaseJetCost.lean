import ArticleOne.I4BaseGrade
import ArticleOne.I4DispersaPolyHouse
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset PowerSeries Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {N D u v : ℕ} {L : ℝ} {F G : PowerSeries K}

def Budget (N D : ℕ) (L : ℝ) (u : ℕ) (F : PowerSeries K) :=
  ∀ n ≤ N, IntegralHouse ((D:K)^u * coeff n F) (u*L)

theorem oneCost : Budget N D L 0 (1:PowerSeries K) := by
  intro n _
  by_cases e : n = 0
  · subst n; simpa using (IntegralHouse.nat (K := K) 1 (L := 0) (by simp))
  · simpa [coeff_one,e] using (IntegralHouse.zero (K := K) 0)

theorem Budget.step (f : Budget N D L u F) (g : Budget N D (L-log (N+1:ℝ)) 1 G) :
    Budget N D L (u+1) (F*G) := by
  intro n hn
  rw [coeff_mul,mul_sum]
  have e : (↑(u+1):ℝ)*L = (u*L+(L-log (N+1:ℝ)))+log (N+1:ℝ) := by push_cast; ring
  rw [e]
  apply IntegralHouse.sum
  · intro z hz
    have t := HasAntidiagonal.mem_antidiagonal.mp hz
    have a := (f z.1 (by omega)).mul (g z.2 (by omega))
    rw [Nat.cast_one,one_mul] at a
    rw [pow_succ,mul_mul_mul_comm]
    simpa using a
  · rw [exp_log (by positivity)]
    simp [Nat.card_antidiagonal,hn]

theorem Budget.powStep (f : Budget N D L u F) (g : Budget N D (L-log (N+1:ℝ)) 1 G)
    (n : ℕ) : Budget N D L (u+n) (F*G^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    exact ih.step g

theorem prodCost {ι : Type} (A : ι → PowerSeries K) (e : ι →₀ ℕ)
    (a : ∀ i, Budget N D (L-log (N+1:ℝ)) 1 (A i)) (s : Finset ι) :
    Budget N D L (∑ i ∈ s, e i) (∏ i ∈ s, A i ^ e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (oneCost (K := K) (N := N) (D := D) (L := L))
  | @insert i t hi ih =>
    rw [sum_insert hi,prod_insert hi,add_comm,mul_comm]
    exact ih.powStep (a i) (e i)

theorem Budget.pad (h : Budget N D L u F) (le : u ≤ v) (hd : (D:ℝ) ≤ exp L) :
    Budget N D L v F := by
  intro n hn
  have t := IntegralHouse.nat (K := K) (D^(v-u)) (L := (↑(v-u):ℝ)*L) (by
    rw [Real.exp_nat_mul,Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd _)
  have e := t.mul (h n hn)
  rw [Nat.cast_pow,← mul_assoc,← pow_add,← add_mul,← Nat.cast_add,Nat.sub_add_cancel le] at e
  exact e
end I4Base.First
