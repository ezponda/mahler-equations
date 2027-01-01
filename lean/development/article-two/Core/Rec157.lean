import Core.Return156

namespace II157
open PowerSeries

theorem recExists {R I D : Type} [CommRing R] [Fintype I] [Fintype D]
    (b : I → PowerSeries R) (hb : ∀ i, PowerSeries.coeff 0 (b i) = 0)
    (A : D → I → I → PowerSeries R) (h : D → ℕ) (big : ∀ d, 2 ≤ h d) :
    ∃ y : I → PowerSeries R, (∀ i, PowerSeries.coeff 0 (y i) = 0) ∧
      ∀ i, y i = b i + ∑ d, ∑ k, A d i k *
        PowerSeries.expand (h d) (by have := big d; omega) (y k) := by
  let T (f : I → PowerSeries R) (i : I) := b i + ∑ d, ∑ k, A d i k *
    PowerSeries.expand (h d) (by have := big d; omega) (f k)
  let eqTo (k : ℕ) (f g : I → PowerSeries R) := ∀ i n, n ≤ k → coeff n (f i) = coeff n (g i)
  have step (k) (f g) (e : eqTo k f g) : eqTo (k+1) (T f) (T g) := by
    intro i n hn
    simp only [T,map_add,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_expand,coeff_expand]
    have hm' := Finset.mem_antidiagonal.mp hm
    have hd := big d
    have lt : m.2 / h d < k+1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    rw [e _ _ (Nat.le_of_lt_succ lt)]
  let a := fun k : ℕ => T^[k] 0
  have recA (k) : a (k+1) = T (a k) := Function.iterate_succ_apply' T k 0
  have stable (k) : eqTo k (a (k+1)) (a k) := by
    induction k with
    | zero =>
      intro i n hn
      obtain rfl := Nat.eq_zero_of_le_zero hn
      change coeff 0 (T 0 i) = coeff 0 (0 : PowerSeries R)
      simp [T,hb]
    | succ k ih => simpa only [recA] using step k _ _ ih
  let f (i : I) : PowerSeries R := mk fun n => coeff n (a n i)
  have agree (k) : eqTo k f (a k) := by
    intro i n hn
    simp only [f,coeff_mk]
    induction k, hn using Nat.le_induction with
    | base => rfl
    | succ k h' ih => exact ih.trans (stable k i n h').symm
  refine ⟨f, fun i => (agree 0 i 0 le_rfl).trans (map_zero (coeff 0)), ?_⟩
  intro i
  ext n
  have hv := agree (n+1) i n (by omega)
  rw [recA] at hv
  exact hv.trans (step n _ _ (agree n) i n (by omega)).symm

end II157
