import Core.Kernel228
noncomputable section
namespace II228
open II191 Finset PowerSeries
open scoped Classical
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M) (z : PowerSeries K)
def Cut (J : ℕ) (u : Row K) := ∀ n (f : PowerSeries K), u n (X^(J+1)*f) = 0

theorem preserves (J : ℕ) (u : Row K) (h : Cut J u) (i : ℕ) :
    Cut J (transport a z u i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro n f
    rw [transport,entry,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro b _
    change (transport a z u i) b.1 (weight a z i b.1 b.2*(X^(J+1)*f)) = 0
    rw [mul_left_comm]
    exact ih _ _
variable [Algebra K ℂ]
def zeros (d : ℕ) := {y : ℂ | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧
  ((a.A d).map (algebraMap K ℂ)).eval y = 0}
def Bound (H : ℕ) : Prop :=
  zeros a m = ∅ ∨ zeros a M = ∅ ∨
    ∃ (p s k : ℕ) (L U C : ℝ), p.Prime ∧ p ∣ q ∧ 0 < L ∧ U ≤ C*L ∧
      (∀ y ∈ zeros a m, L ≤ -Real.log ‖y‖) ∧ (∀ y ∈ zeros a M, -Real.log ‖y‖ ≤ U) ∧
      (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 → ∀ i j : ℕ, 0 < i → 0 < j → i.Coprime j →
        t^i ∈ zeros a M → t^j ∈ zeros a M →
        j.factorization p ≤ i.factorization p + s*q.factorization p) ∧
      (∀ i : ℕ, ((M:ℝ)/m)^i ≤ C*((q:ℝ)*m)^s → i ≤ k) ∧ H = 1+s+k

theorem depth (x : K) (hx : 0 < ‖algebraMap K ℂ x‖) (lt : ‖algebraMap K ℂ x‖ < 1)
    (hz : constantCoeff z = x) (u : Row K) (hu : Valid q u) (H : ℕ) (b : Bound a H)
    (n : ℕ) (hn : H ≤ n) : transport a z u n = 0 ↔ transport a z u H = 0 := by
  let R := run a z u hu
  have bad (d i j) (e : R.bad d i j) :
      0 < j ∧ (algebraMap K ℂ x)^(q^i*j) ∈ zeros a d := by
    have eq := e.2
    rw [hz] at eq
    refine ⟨e.1,by rw [norm_pow];exact pow_pos hx _,by rw [norm_pow];exact pow_lt_one₀ hx.le lt (Nat.mul_pos (pow_pos a.pq i) e.1).ne',?_⟩
    rw [← map_pow,Polynomial.eval_map_apply,eq,map_zero]
  have ctl : R.Control H := by
    rcases b with e|e|⟨p,s,k,L,U,C,hp,pd,pl,ul,lo,hi,pairs,cap,rfl⟩
    · exact Or.inl (fun i j h => by have y := (bad _ _ _ h).2; simp [e] at y)
    · exact Or.inr (Or.inl (fun i j h => by have y := (bad _ _ _ h).2; simp [e] at y))
    exact R.controlOfZeros (zeros a) _ hx lt bad hp pd pl ul lo hi pairs cap
  simpa only [R,run,Finsupp.support_eq_empty] using R.theorem61 ctl n hn
def kernel (J h : ℕ) := {u : Row K | Valid q u ∧ Cut J u ∧ transport a z u h = 0}
theorem theorem61 (x : K) (hx : 0 < ‖algebraMap K ℂ x‖) (lt : ‖algebraMap K ℂ x‖ < 1)
    (hz : constantCoeff z = x) (H : ℕ) (b : Bound a H)
    (J n : ℕ) (hn : H ≤ n) : kernel a z J n = kernel a z J H := by
  ext u
  simp only [kernel,Set.mem_setOf_eq]
  by_cases hu : Valid q u
  · rw [depth a z x hx lt hz u hu H b n hn]
  simp [hu]
end II228
