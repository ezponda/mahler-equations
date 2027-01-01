import ArticleOne.I4DispersaReady
noncomputable section
namespace I4Base.Reduction
open ArticleI Moduli I4Dispersa Filter Finset Real Chebyshev
open scoped Classical

def LogSmall (m E : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, log (E H) ≤ (m H : ℝ)^ε

theorem upperBase (n : ℕ) : log (base ∅ n) ≤ log 4*n := by
  apply le_trans _ (theta_le_log4_mul_x (Nat.cast_nonneg n))
  rw [base,Nat.cast_prod,Real.log_prod,theta,Nat.floor_natCast]
  · simp [factors]
  · exact fun q t => Nat.cast_ne_zero.mpr (primeFactors ∅ n q t).ne_zero

theorem primeBound {n d E : ℕ} (e : 0 < E)
    (h : log E + log 4*d < log (base ∅ n)) :
    ∃ p : ℕ, Nat.Prime p ∧ d < p ∧ ¬ p ∣ E ∧ p ≤ n := by
  by_contra! no
  have v : factors ∅ n ⊆ (E * base ∅ d).primeFactors := by
    intro p t
    have pr := primeFactors ∅ n p t
    have pos := basePos ∅ d
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,(Nat.mul_pos e pos).ne'⟩
    by_cases b : d < p
    · apply dvd_mul_of_dvd_left
      by_contra f
      exact (no p pr b f).not_ge (mem_Ioc.mp (mem_filter.mp t).1).2
    · apply dvd_mul_of_dvd_right
      exact dvd_prod_of_mem id (show p ∈ factors ∅ d from
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,le_of_not_gt b⟩,pr,notMem_empty _⟩)
  have dvd : base ∅ n ∣ E * base ∅ d := dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id v) (Nat.prod_primeFactors_dvd _)
  have le := Nat.le_of_dvd (Nat.mul_pos e (basePos ∅ d)) dvd
  have l := Real.log_le_log (Nat.cast_pos.mpr (basePos ∅ n))
    (show (base ∅ n : ℝ) ≤ ↑(E * base ∅ d) by exact_mod_cast le)
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr e.ne')
    (Nat.cast_ne_zero.mpr (basePos ∅ d).ne')] at l
  linarith [upperBase d]

def valid (d E p : ℕ) := Nat.Prime p ∧ d < p ∧ ¬ p ∣ E
def pick (d E : ℕ) : ℕ := if h : ∃ p, valid d E p then Nat.find h else 2

theorem least {n d E : ℕ} (e : 0 < E)
    (h : log E + log 4*d < log (base ∅ n)) :
    valid d E (pick d E) ∧ pick d E ≤ n := by
  obtain ⟨p,hp,l,u,w⟩ := primeBound e h
  have t : valid d E p := ⟨hp,l,u⟩
  have x : ∃ p, valid d E p := ⟨p,t⟩
  rw [pick,dif_pos x]
  exact ⟨Nat.find_spec x,(Nat.find_min' x t).trans w⟩
end I4Base.Reduction
