import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoEv
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter
open scoped Classical
noncomputable section

/-- 0 = box shifts eH, 1 = seed terms ts, 2 = centre and nonzero offset. -/
def quota (B D : ℕ) (j : Fin 3) : ℕ := if j = 0 then B else if j = 1 then D else 2
def exponent (ρ : ℝ) (j : Fin 3) : ℝ := if j = 0 then 0 else if j = 1 then 2*ρ else ρ

theorem boxExpansion [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C) (tiny : (2*(D:ℝ)+5)*ρ < 1/2) :
    ∀ᶠ Q : ℝ in atTop, ∀ {x w n i : ℕ} (s p : Finset (Fin N)) (y : Fin N → ℤ)
      (d : Fin N) (cut : ℤ) (m r : Fin N → ℕ) (g : Fin N → Fin 3),
      d ∉ s → y d = -(x:ℤ) → Q ≤ x → (cut:ℝ) ≤ Q^((1:ℝ)/2+ρ) →
      (∀ k ∈ insert d s, (y k).natAbs = m k*r k) →
      (∀ k ∈ insert d s, 0 < m k ∧ 0 < r k) →
      (∀ k ∈ insert d s, (r k).primeFactors ⊆ S) →
      (∀ k ∈ insert d s, (m k:ℝ) ≤ C*Q^(exponent ρ (g k))) →
      (∀ j, ((insert d s).filter (fun k => g k = j)).card ≤ quota B D j) →
      ∑ k ∈ s, y k = x → ∑ k ∈ p, y k = i →
      (∀ k ∈ p, (w:ℤ) < y k) → (∀ k ∈ s, k ∉ p → |y k| ≤ cut) →
      Nonempty (Expansion x w n i) := by
  let γ := (2*(D:ℝ)+3)*ρ
  have pos : 0 < γ := by unfold γ; positivity
  have gap : ∑ j, ((quota B D j:ℝ)*exponent ρ j) < γ := by
    simp [Fin.sum_univ_succ,quota,exponent,γ]
    linarith
  have ep (j : Fin 3) : 0 ≤ exponent ρ j := by unfold exponent; split_ifs <;> positivity
  have costs := windowOutsideBudget (I := Fin N) S (quota B D) (exponent ρ)
    (fun _ => C) (fun _ => hc) ep γ gap
  filter_upwards [costs,fromSubspace S hs N γ ρ pos hp,eventually_gt_atTop (1:ℝ)] with Q cost ev hQ
  intro x w n i s p y d cut m r g hd yd hx hcut read positive smooth cap count
  have nz (k) (hk : k ∈ insert d s) : y k ≠ 0 :=
    Int.natAbs_pos.mp ((read k hk).symm ▸ Nat.mul_pos (positive k hk).1 (positive k hk).2)
  have room : Q^(γ+ρ)*(cut:ℝ) < x := by
    have q : 0 < Q := by linarith
    apply lt_of_lt_of_le _ hx
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg q.le _))
    rw [← Real.rpow_add q]
    exact (Real.rpow_lt_rpow_of_exponent_lt hQ
      (show γ+ρ+(1/2+ρ) < 1 by unfold γ; linarith)).trans_eq (Real.rpow_one Q)
  exact ev s p y d cut hd yd (by simpa using card_le_univ (insert d s)) nz
    (cost _ y m r g read positive smooth cap (by intro j; convert count j using 2; congr 1)) room

end
end I4Descenso
