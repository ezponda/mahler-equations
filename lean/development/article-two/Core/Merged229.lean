import Core.Depth228
import Core.Total226
noncomputable section
namespace II229
open II228 Finset Polynomial
open scoped Classical
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)
abbrev PolyRow (K : Type) [Field K] := ℕ →₀ Polynomial K
def product (h : ℕ) (u : PolyRow K) (b : ℕ × ℕ) :=
  u b.1 * (a.A b.2).comp (X^(q^h*b.1))
def merged : ℕ → PolyRow K
  | 0 => Finsupp.single 1 1
  | h+1 => ∑ b ∈ (merged h).support ×ˢ a.S, Finsupp.single (b.1*b.2) (product a h (merged h) b)
theorem next (h k : ℕ) :
    merged a (h+1) k = ∑ b ∈ (((merged a h).support ×ˢ a.S).filter fun b => b.1*b.2 = k),
      product a h (merged a h) b := by
  simp [merged,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_filter]
theorem valid (h n : ℕ) (hn : n ∈ (merged a h).support) : 0 < n ∧ n.Coprime q ∧ m^h ≤ n := by
  induction h generalizing n with
  | zero =>
    simp [merged] at hn
    subst n
    simp
  | succ h ih =>
    rw [Finsupp.mem_support_iff,next] at hn
    obtain ⟨⟨b,d⟩,hd,_⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hbd,e⟩ := mem_filter.mp hd
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    obtain ⟨p,c,lo⟩ := ih _ hb
    rw [← e,pow_succ]
    exact ⟨Nat.mul_pos p (a.pm.trans_le (a.bounds d hd).1),c.mul_left (a.cop d hd),
      Nat.mul_le_mul lo (a.bounds d hd).1⟩
theorem minimum (nz : a.A m ≠ 0) (h : ℕ) : merged a h (m^h) ≠ 0 := by
  induction h with
  | zero => simp [merged]
  | succ h ih =>
    rw [next,Finset.sum_eq_single_of_mem (m^h,m) (by
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Finsupp.mem_support_iff.mpr ih,a.lo⟩,(pow_succ m h).symm⟩)]
    · apply mul_ne_zero ih
      rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.expand_ne_zero (Nat.mul_pos (pow_pos a.pq h) (pow_pos a.pm h))]
      exact nz
    rintro ⟨b,d⟩ hb ne
    obtain ⟨hbd,e⟩ := mem_filter.mp hb
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    have le := (valid a h b hb).2.2
    have lo := (a.bounds d hd).1
    change b*d = m^(h+1) at e
    rw [pow_succ] at e
    have eq : b = m^h := le_antisymm (Nat.le_of_mul_le_mul_right
      (le_trans (Nat.mul_le_mul_left b lo) e.le) a.pm) le
    subst b
    exact (ne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos a.pm _) e))).elim
def dual (z : PowerSeries K) (j : ℕ) (u : PolyRow K) : Row K :=
  u.mapRange (fun p => block (PowerSeries.coeff j) (aeval z p)) (by
    ext f; simp [block])
theorem read (z : PowerSeries K) (j : ℕ) (u : PolyRow K) (k : ℕ) (f : PowerSeries K) :
    dual z j u k f = PowerSeries.coeff j (aeval z (u k)*f) := rfl
theorem commute (z : PowerSeries K) (j h : ℕ) :
    transport a z (dual z j (merged a 0)) h = dual z j (merged a h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [II228.transport,ih]
    ext k f
    rw [entry,LinearMap.sum_apply,read,next,map_sum,Finset.sum_mul,map_sum]
    have termEq (b : ℕ × ℕ) : term a z h (dual z j (merged a h)) b f =
        PowerSeries.coeff j (aeval z (product a h (merged a h) b)*f) := by
      change dual z j (merged a h) b.1 (weight a z h b.1 b.2*f) = _
      simp only [read,product,map_mul,aeval_comp,map_pow,aeval_X,mul_assoc,weight]
    simp only [termEq]
    apply Finset.sum_subset
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (Finsupp.support_mapRange) (Subset.refl _)
    · intro b hb he
      have off : b.1 ∉ (dual z j (merged a h)).support :=
        fun e => he (mem_filter.mpr ⟨mem_product.mpr ⟨e,(mem_product.mp (mem_filter.mp hb).1).2⟩,
          (mem_filter.mp hb).2⟩)
      have e := Finsupp.notMem_support_iff.mp off
      have E := LinearMap.congr_fun e (weight a z h b.1 b.2*f)
      change dual z j (merged a h) b.1 _ = 0 at E
      rw [read] at E
      simpa only [product,map_mul,aeval_comp,aeval_X,map_pow,mul_assoc,weight] using E
end II229
