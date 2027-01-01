import AppendixA.Order.Basic

/-!
# Run 158 · orders `ν` and minima `μ` along an arc (mult.tex 70–77)

Generalizes the inherited `MahlerII.Mult` calculus (Lean-II-R6, `Cut.lean`) from `Fin n` to an
arbitrary index type and to `A152.mu` (an infimum over the ideal).
-/

noncomputable section

namespace A158

open MvPolynomial A152 PowerSeries

universe u v

variable {C : Type u} [Field C] {σ : Type v} (arc : σ → PowerSeries C)

lemma nu_mul (P Q : MvPolynomial σ C) : nu arc (P * Q) = nu arc P + nu arc Q := by
  simp [nu, map_mul, order_mul]

lemma nu_pow (P : MvPolynomial σ C) (a : ℕ) : nu arc (P ^ a) = a • nu arc P := by
  simp [nu, map_pow, order_pow]

lemma nu_one : nu arc (1 : MvPolynomial σ C) = 0 := by simp [nu]

lemma nu_add (P Q : MvPolynomial σ C) : min (nu arc P) (nu arc Q) ≤ nu arc (P + Q) := by
  simpa [nu, map_add] using min_order_le_order_add (aeval arc P) (aeval arc Q)

lemma nu_unit {u : MvPolynomial σ C} (hu : IsUnit u) : nu arc u = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := congrArg (nu arc) hv
  rw [nu_mul, nu_one] at h
  exact (add_eq_zero.mp h).1

lemma nu_prod {k : ℕ} (f : Fin k → MvPolynomial σ C) (a : Fin k → ℕ) :
    nu arc (∏ j, f j ^ a j) = ∑ j, a j • nu arc (f j) := by
  simp only [nu, map_prod, map_pow]
  rw [order_prod]; simp [order_pow]

lemma nu_multiset_prod (s : Multiset (MvPolynomial σ C)) :
    nu arc s.prod = (s.map (nu arc)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [nu_one]
  | cons a s ih => simp [nu_mul, ih]

lemma le_mu_iff {I : Ideal (MvPolynomial σ C)} {w : ℕ∞} :
    w ≤ mu arc I ↔ ∀ Q ∈ I, w ≤ nu arc Q := by
  simp [mu, le_iInf_iff]

lemma mu_le_nu {I : Ideal (MvPolynomial σ C)} {Q : MvPolynomial σ C} (hQ : Q ∈ I) :
    mu arc I ≤ nu arc Q :=
  iInf₂_le Q hQ

lemma mu_anti {I J : Ideal (MvPolynomial σ C)} (h : I ≤ J) : mu arc J ≤ mu arc I :=
  (le_mu_iff arc).2 fun _ hQ => mu_le_nu arc (h hQ)

lemma mu_attained (I : Ideal (MvPolynomial σ C)) : ∃ Q ∈ I, nu arc Q = mu arc I := by
  have e : mu arc I = ⨅ Q : I, nu arc Q := by rw [mu, iInf_subtype']
  obtain ⟨Q, hQ⟩ := ENat.exists_eq_iInf (fun Q : I => nu arc Q)
  exact ⟨Q, Q.2, hQ.trans e.symm⟩

lemma mu_span_singleton (F : MvPolynomial σ C) : mu arc (Ideal.span {F}) = nu arc F := by
  refine le_antisymm (mu_le_nu arc (Ideal.mem_span_singleton_self F)) ((le_mu_iff arc).2 ?_)
  intro G hG
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hG
  rw [nu_mul]; exact le_add_self

/-- Every element of `I(X) + (Q)` has order at least `w` (mult.tex 214). -/
lemma le_nu_of_mem_sup {X : Ideal (MvPolynomial σ C)} {Q : MvPolynomial σ C} {w : ℕ∞}
    (hX : w ≤ mu arc X) (hQ : w ≤ nu arc Q) :
    ∀ R ∈ X ⊔ Ideal.span {Q}, w ≤ nu arc R := by
  intro R hR
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hR
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have h1 := (le_mu_iff arc).1 hX x hx
  have h2 : w ≤ nu arc (c * Q) := by rw [nu_mul]; exact hQ.trans le_add_self
  exact (le_min h1 h2).trans (nu_add arc _ _)

/-- Weighted product of primes (mult.tex 214–222); inherited `cut_from_prime_product`. -/
theorem cut_from_prime_product {k : ℕ} (P : Fin k → Ideal (MvPolynomial σ C))
    (a : Fin k → ℕ) (J : Ideal (MvPolynomial σ C)) (hprod : (∏ j, P j ^ a j) ≤ J)
    (N : ℕ) (hN : ∑ j, a j ≤ N) (w : ℕ∞) (hw : 0 < w) (hJ : ∀ Q ∈ J, w ≤ nu arc Q) :
    ∃ j, w ≤ N * mu arc (P j) := by
  classical
  choose f hfP hfmu using fun j => mu_attained arc (P j)
  have hmem : (∏ j, f j ^ a j) ∈ J :=
    hprod (Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hfP j) _)
  have h1 : w ≤ ∑ j, a j • mu arc (P j) := by
    have := hJ _ hmem
    rwa [nu_prod, Finset.sum_congr rfl (fun j _ => by rw [hfmu j])] at this
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at h1; exact absurd hw (by simp [h1])
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => mu arc (P j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨j0, h1.trans ?_⟩
  calc ∑ j, a j • mu arc (P j) ≤ ∑ j, a j • mu arc (P j0) :=
        Finset.sum_le_sum fun j _ => nsmul_le_nsmul_right (hj0 j (Finset.mem_univ _)) _
    _ = (∑ j, a j : ℕ) • mu arc (P j0) := by rw [Finset.sum_smul]
    _ ≤ N • mu arc (P j0) := nsmul_le_nsmul_left (by simp) hN
    _ = N * mu arc (P j0) := by rw [nsmul_eq_mul]

end A158
