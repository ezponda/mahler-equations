import Exact.PositiveStep

/-! No dependence on the z-degree enters the number of eliminations. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {Y I : Type} [Fintype I] [Fintype Y] {y : Y → Series} {x : I → Series} {p : ℕ}

theorem fastPrecision (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (fx : ∀ i, x i ∈ fixedMod p)
    (step : positiveStep p y x) (hy : contactList y) (d e : ℕ) :
    ∃ B : ℕ, ∀ h n : ℕ, ∀ P : GermPoly I, P ≠ 0 → limited d P → priced y h e P →
      eval x P ∈ precision n → n ≤ B*(h+1) := by
  induction d generalizing e with
  | zero =>
    obtain ⟨B,locate⟩ := hy e
    refine ⟨B,?_⟩
    intro h n P ne bd a high
    obtain ⟨Q,t,val⟩ := a 0
    have nq : Q ≠ 0 := by
      intro z
      rw [z,map_zero] at val
      exact ne (by rw [limitedConstant bd,← val,map_zero])
    obtain ⟨i,le,nz⟩ := locate h Q nq t
    rw [limitedConstant bd,eval_C,← val] at high
    by_contra v
    exact nz (PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp high) i (by omega))
  | succ d ih =>
    have aux (l e : ℕ) : ∃ B : ℕ, ∀ h n : ℕ, ∀ P : GermPoly I, P ≠ 0 → limited (d+1) P →
        priced y h e P → (topSet (d+1) P).card ≤ l →
        eval x P ∈ precision n → n ≤ B*(h+1) := by
      induction l generalizing e with
      | zero =>
        obtain ⟨B,applyLow⟩ := ih e
        refine ⟨B,?_⟩
        intro h n P ne bd a cnt
        exact applyLow h n P ne (limitedOfEmpty bd (card_eq_zero.mp (Nat.eq_zero_of_le_zero cnt))) a
      | succ l lower =>
        obtain ⟨A,t⟩ := ih e
        obtain ⟨B,red⟩ := positiveReplacement hp fy li fx step d e
        obtain ⟨C,c⟩ := lower (e+e)
        refine ⟨A+C*B,?_⟩
        intro h n P ne bd a cnt high
        rw [add_mul,mul_assoc]
        by_cases z : topSet (d+1) P = ∅
        · exact (t h n P ne (limitedOfEmpty bd z) a high).trans (Nat.le_add_right _ _)
        obtain ⟨H,Q,b,nq,q,pr,r,ev⟩ := red h n P bd a (nonempty_iff_ne_empty.mpr z) high
        exact (c H n Q nq q pr (by omega) ev).trans
          ((Nat.mul_le_mul_left C b).trans (Nat.le_add_left _ _))
    obtain ⟨C,t⟩ := aux (Fintype.card (I → Fin (d+1+1))) e
    exact ⟨C,fun h n P ne bd pr => t h n P ne bd pr (topCard P _)⟩
end ArticleI
