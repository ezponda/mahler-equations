import Exact.FixedReduction

/-! A common polynomial cuts off the dense prefix. Above the cutoff the
support lies in a single lattice. Each coefficient of a polynomial row can
then be tested separately against the same constant rows. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {I : Type} {h k m t n : ℕ} {u w : Series}

theorem shortVanish (a : shortZ h u) (b : h < n) : coeff n u = 0 := by
  obtain ⟨P,le,rfl⟩ := a
  rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (le.trans_lt b)]

theorem shortMul (a : shortZ h u) (b : shortZ k w) : shortZ (h+k) (u*w) := by
  obtain ⟨P,le,rfl⟩ := a
  obtain ⟨Q,lt,rfl⟩ := b
  exact ⟨P*Q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add le lt),Polynomial.coe_mul _ _⟩

theorem latticeCoeff (a : shortZ h u) (b : h < m) (c : t ≤ h) (d : k+h < n)
    (div : m ∣ n) (s : ∀ l > k, coeff l w ≠ 0 → m ∣ l) :
    coeff (t+n) (u*w) = coeff t u * coeff n w := by
  rw [coeff_mul,sum_eq_single (t,n)]
  · rintro ⟨i,j⟩ mem ne
    have e : i+j = t+n := mem_antidiagonal.mp mem
    change coeff i u * coeff j w = 0
    by_cases v : h < i
    · rw [shortVanish a v,zero_mul]
    by_cases z : coeff j w = 0
    · rw [z,mul_zero]
    have r := congrArg (· % m) e
    rw [Nat.add_mod,Nat.add_mod t,Nat.mod_eq_zero_of_dvd div,
      Nat.mod_eq_zero_of_dvd (s _ (by omega) z),add_zero,add_zero,
      Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : i < m),
      Nat.mod_eq_of_lt (by omega : t < m)] at r
    exact (ne (Prod.ext r (by dsimp;omega))).elim
  · simp

theorem rowFromLattice [Fintype I] {x : I → Series} (F : Series)
    (a : shortZ k F) (b : h < m)
    (s : ∀ i l, k < l → coeff l (F*x i) ≠ 0 → m ∣ l)
    (test : ∀ c : I → K, (∀ l > k+h, ∑ i, c i * coeff l (F*x i) = 0) → ∀ i, c i = 0) :
    rowTestZ h x := by
  intro u v U V eq i
  apply (forall_coeff_eq_zero _).mp
  intro t
  by_cases le : t ≤ h
  · suffices ∀ j, coeff t (u j) = 0 from this i
    apply test
    intro n high
    by_cases div : m ∣ n
    · have r := congrArg (fun w => coeff (t+n) (F*w)) eq
      change coeff (t+n) (F*∑ i, u i * x i) = coeff (t+n) (F*v) at r
      rw [Finset.mul_sum,map_sum,shortVanish (shortMul a V) (by omega)] at r
      refine Eq.trans ?_ r
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm F,latticeCoeff (U j) b le high div (s j)]
    apply sum_eq_zero
    intro j _
    rw [show coeff n (F*x j) = 0 from by_contra fun z => div (s j n (by omega) z),mul_zero]
  exact shortVanish (U i) (by omega)
end ArticleI
