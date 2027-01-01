import Lattices.Conclusion

namespace Lattice
noncomputable section
open ShortB
open scoped Classical

def lambert (z : ℂ) := z / (1-z)
def monoid (I : Set ℕ) := {d | supported I d}

/-- Identification with the full monoid, including 1, all prime powers
and all products. Both orders of summation have been justified. -/
theorem lambert_sum (I : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun d : ↥(monoid I) => lambert (z^d.val)) (T I z) := by
  let g := fun m d : ℕ => if d ∈ m.divisors ∧ supported I d then z^m else 0
  have off (m d : ℕ) (h : d ∉ m.divisors) : g m d = 0 := if_neg (fun e => h e.1)
  have summ : Summable (Function.uncurry g) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
    constructor
    · intro m
      exact summable_of_ne_finset_zero (s := m.divisors) (fun d h => by
        simp [Function.uncurry,off m d h])
    · apply (major (norm_nonneg z) hz).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      intro m
      rw [tsum_eq_sum (s := m.divisors) (fun d h => by simp [Function.uncurry,off m d h])]
      calc
        _ ≤ ∑ _ ∈ m.divisors, ‖z‖^m := by
          apply Finset.sum_le_sum
          intro d _
          simp only [Function.uncurry_apply_pair,g]
          split <;> simp [norm_pow]
        _ ≤ (m:ℝ)*‖z‖^m := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self m)
            (pow_nonneg (norm_nonneg z) _)
  have by_row (m : ℕ) : ∑' d, g m d = term I 1 z m := by
    rw [tsum_eq_sum (off m),term,column_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [g,hd,true_and]
    simp [chi]
  have by_col (d : ↥(monoid I)) : ∑' m, g m d.val = lambert (z^d.val) := by
    have sup : supported I d.val := d.property
    have pos := Nat.pos_of_ne_zero sup.1
    let u := fun k : ℕ => d.val*(k+1)
    have inj : Function.Injective u := fun i j h =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left pos h)
    have sub : Function.support (fun m => g m d.val) ⊆ Set.range u := by
      intro m hm
      by_cases h : d.val ∈ m.divisors
      · obtain ⟨⟨b,e⟩,nz⟩ := Nat.mem_divisors.mp h
        cases b with
        | zero => simp [e] at nz
        | succ k => exact ⟨k,e.symm⟩
      exact False.elim (hm (off _ _ h))
    rw [← inj.tsum_eq sub]
    have lt : ‖z^d.val‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz sup.1
    have e (k : ℕ) : g (u k) d.val = (z^d.val)^k * z^d.val := by
      have hd : d.val ∈ (u k).divisors := Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _,mul_ne_zero sup.1 (Nat.succ_ne_zero _)⟩
      rw [show g (u k) d.val = z^(u k) from if_pos ⟨hd,sup⟩]
      rw [show u k = d.val*(k+1) from rfl,pow_mul,pow_succ]
    simp_rw [e]
    rw [((hasSum_geometric_of_norm_lt_one lt).mul_right _).tsum_eq,lambert,div_eq_mul_inv,mul_comm]
  have out : ∀ d ∉ Set.range (Subtype.val : ↥(monoid I) → ℕ), (∑' m, g m d) = 0 := by
    intro d h
    have n : ¬supported I d := fun a => h ⟨⟨d,a⟩,rfl⟩
    simp [g,n]
  have h : HasSum (fun d => ∑' m, g m d) (T I z) := by
    have e : (∑' d, ∑' m, g m d) = T I z := by
      rw [summ.tsum_comm]
      simp_rw [by_row]
      rfl
    rw [← e]
    exact summ.prod_symm.prod.hasSum
  have hs := (Subtype.val_injective.hasSum_iff out).mpr h
  change HasSum (fun d : ↥(monoid I) => ∑' m, g m d.val) (T I z) at hs
  simpa only [by_col] using hs
end
end Lattice
