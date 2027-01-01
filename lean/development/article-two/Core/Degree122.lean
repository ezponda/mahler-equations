import Core.Tri121
import Mathlib.Algebra.MvPolynomial.CommRing
noncomputable section
namespace II122
open MvPolynomial Finset WittVector
variable {K A I : Type} [Field K] [CommRing A] {p : ℕ} [hp : Fact p.Prime]
def bounded (f : MvPolynomial I K →+* A) (d : ℕ) (x : A) :=
  ∃ P, f P = x ∧ P.totalDegree ≤ d
theorem clear (f : MvPolynomial I K →+* A) [CharZero K] (D : A)
    (z : WittVector p A) (d N : ℕ)
    (h : ∀ s < N, bounded f (d*p^s) (D^(p^s) * ghostComponent s z)) :
    ∀ s < N, bounded f (d*p^s) (D^(p^s) * z.coeff s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    obtain ⟨B,hB,dB⟩ := h s hs
    have low (i : ℕ) (hi : i ∈ range s) := ih i (mem_range.mp hi) (lt_trans (mem_range.mp hi) hs)
    unfold bounded at low
    choose! P hP dP using low
    let T := ∑ i ∈ range s, C ((p:K)^i) * P i ^ p^(s-i)
    have dt : T.totalDegree ≤ d*p^s := by
      apply totalDegree_finsetSum_le
      intro i hi
      refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C,zero_add]
      refine (totalDegree_pow ..).trans ?_
      have e : p^s = p^i * p^(s-i) := by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
      have a := Nat.mul_le_mul_right (p^(s-i)) (dP i hi)
      rw [e,← mul_assoc]
      rw [mul_comm _ (P i).totalDegree]; exact a
    refine ⟨C (((p:K)^s)⁻¹) * (B-T),?_,(totalDegree_mul ..).trans ?_⟩
    · have et : f T = D^(p^s) * II118.lowerSum p s z.coeff := by
        unfold T II118.lowerSum
        rw [map_sum,mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_mul,map_pow f,hP i hi,mul_pow,← pow_mul,← pow_add,
          Nat.add_sub_of_le (mem_range.mp hi).le,map_pow,map_natCast,map_pow,map_natCast]
        ring
      have u : f (C (((p:K)^s)⁻¹)) * (p:A)^s = 1 := by
        have v := congrArg (f.comp C) (inv_mul_cancel₀ (pow_ne_zero s (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:K) ≠ 0)))
        simpa only [map_mul,map_pow,map_natCast,map_one,RingHom.comp_apply] using v
      rw [map_mul,map_sub,hB,et,II118.formula]
      linear_combination D^(p^s) * z.coeff s * u
    · rw [totalDegree_C,zero_add]
      exact (totalDegree_sub ..).trans (max_le dB dt)
theorem scale (f : MvPolynomial I K →+* A) (D : MvPolynomial I K)
    {d e : ℕ} (a : D.totalDegree ≤ d) {x : A}
    (b : bounded f (d+e) (f D * x)) {n : ℕ} (hn : 0 < n) :
    bounded f ((d+e)*n) (f D ^ n * x) := by
  obtain ⟨B,hB,dB⟩ := b
  obtain _|m := n
  · omega
  refine ⟨D^m * B,?_,(totalDegree_mul ..).trans ?_⟩
  · rw [map_mul,map_pow,hB,pow_succ,mul_assoc]
  · rw [Nat.mul_succ]
    exact Nat.add_le_add ((totalDegree_pow ..).trans (by rw [mul_comm m]; exact Nat.mul_le_mul_right _ (by omega))) dB
theorem common [CharZero K] (f : MvPolynomial I K →+* A) (D : MvPolynomial I K)
    (z : WittVector p A) {d e N : ℕ} (a : D.totalDegree ≤ d)
    (h : ∀ s < N, bounded f (d+e) (f D * ghostComponent s z)) :
    ∀ s < N, bounded f ((d+e)*p^N) (f D ^ (p^N) * z.coeff s) := by
  intro s hs
  obtain ⟨B,hB,dB⟩ := clear f (f D) z (d+e) N
    (fun i hi => scale f D a (h i hi) (pow_pos hp.out.pos i)) s hs
  have t := Nat.sub_add_cancel (Nat.pow_le_pow_right hp.out.pos hs.le)
  refine ⟨D^(p^N-p^s)*B,?_,(totalDegree_mul ..).trans ?_⟩
  · rw [map_mul,map_pow,hB,← mul_assoc,← pow_add,t]
  · refine (Nat.add_le_add (totalDegree_pow ..) dB).trans ?_
    have l := Nat.mul_le_mul_left (p^N-p^s) (show D.totalDegree ≤ d+e by omega)
    rw [mul_comm _ (d+e)] at l
    exact (Nat.add_le_add l (le_refl ((d+e)*p^s))).trans_eq (by rw [← Nat.mul_add,t])
