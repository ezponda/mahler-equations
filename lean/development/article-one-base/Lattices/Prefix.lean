import Lattices.Tail
/-! Recovery of the response bound from a single membership decision.
Other labels may change simultaneously, including on an overlapping set. -/
noncomputable section
namespace ShortB
open scoped Classical
open Filter Topology
variable {ι E : Type} [Field E] [Algebra E ℂ]

lemma strip_sum (a : ι → ℂ) (v : ℕ → ι → E) (t : ℂ) (d : ℕ) (i : ι) :
    strip a v t d i = a i + ∑ j ∈ Finset.range d, t^j * algebraMap E ℂ (v j i) := by
  induction d with
  | zero => simp [strip]
  | succ d ih =>
    rw [strip,line,ih,Finset.sum_range_succ,add_assoc]

lemma match_head {p D : ℕ} (hp : 0 < p) (J I : Set ℕ) (n : ℕ) (z : ℂ)
    (w : ℕ → ℂ)
    (change : ∀ j < D*p, column ℂ I n j - column ℂ J n j =
      if p ∣ j then w (j/p) else 0) :
    (∑ j ∈ Finset.range (D*p), term I n z j) -
    (∑ j ∈ Finset.range (D*p), term J n z j) =
    ∑ d ∈ Finset.range D, (z^p)^d*w d := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ Finset.range (D*p), if p ∣ j then z^j*w (j/p) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [term,term,← mul_sub,change j (Finset.mem_range.mp hj),mul_ite,mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij' (fun d _ => p*d) (fun j _ => j/p) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,dvd_mul_right _ _⟩
        rw [Nat.mul_comm D]
        exact (Nat.mul_lt_mul_left hp).mpr (Finset.mem_range.mp hd)
      · intro j hj
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      · intro d _
        exact Nat.mul_div_cancel_left _ hp
      · intro j hj
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
      · intro d _
        rw [Nat.mul_div_cancel_left _ hp,pow_mul]

def cols (E : Type) [Field E] (I : ι → Set ℕ) (n : ι → ℕ) (J : Set ι) :=
  row (fun i => column E (I i) (n i)) J

def vals (I : ι → Set ℕ) (n : ι → ℕ) (z : ℂ) (i : ι) := value (I i) (n i) z

lemma prefix_bound {z : ℂ} {r : ℝ} (lt : ‖z‖ < r) (hr : r < 1)
    (D : ℕ) {p : ℕ} (hp : p.Prime)
    (I B : ι → Set ℕ) (n : ι → ℕ) (J : Set ι) (i : ι)
    (pattern : p ∈ I i ↔ i ∈ J)
    (bits : ∀ q : ℕ, q.Prime → q < D*p → (q ∈ B i ↔ q ∈ I i \ {p})) :
    ‖strip (vals B n z) (cols E I n J) (z^p) D i - vals I n z i‖ ≤
      2 * mass r * (‖z‖/r)^(D*p) := by
  have e := match_head (D := D) hp.pos (B i) (I i) (n i) z
    (fun j => algebraMap E ℂ (cols E I n J j i))
  have b : ∀ j < D*p, column ℂ (I i) (n i) j - column ℂ (B i) (n i) j =
      if p ∣ j then algebraMap E ℂ (cols E I n J (j/p) i) else 0 := by
    intro j hj
    by_cases h : i ∈ J
    · simp only [cols,row,if_pos h,map_column]
      exact prefix_response hp (pattern.mpr h) _ _ _ (fun q hq hle => bits q hq (hle.trans_lt hj))
    · have hq : I i \ {p} = I i := by
        ext u
        simp only [Set.mem_sdiff,Set.mem_singleton_iff]
        exact and_iff_left_of_imp (fun uI e => h (pattern.mp (e ▸ uI)))
      rw [hq] at bits
      have g := local_column (K := ℂ) (B i) (I i) (n i) j
        (fun q hq hle => bits q hq (hle.trans_lt hj))
      simp [g,cols,row,h]
  rw [strip_sum,← e b]
  unfold vals
  rw [show ∀ x a b y : ℂ, x + (a - b) - y = (x-b) - (y-a) by intros; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul,add_mul]
  exact add_le_add (uniform_tail _ _ _ lt hr) (uniform_tail _ _ _ lt hr)

lemma remainders {z : ℂ} (hz : z ≠ 0) (lt : ‖z‖ < 1)
    (I : ι → Set ℕ) (n : ι → ℕ) (J : Set ι) (B : ℕ → ι → Set ℕ)
    (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime)
    (pattern : ∀ k i, p k ∈ I i ↔ i ∈ J)
    (bits : ∀ D : ℕ, ∀ᶠ k in atTop, ∀ i q, Nat.Prime q → q < D*p k →
        (q ∈ B k i ↔ q ∈ I i \ {p k})) :
    Remainders (vals I n z) (cols E I n J) (fun k => vals (B k) n z)
      (fun k => z^(p k)) := by
  intro d _ i
  obtain ⟨r,h1,h2,h3⟩ := radius (norm_pos_iff.mpr hz) lt d
  let v := cols E I n J
  let w := algebraMap E ℂ (v (d+1) i)
  refine ⟨2 * mass r + ‖w‖,?_⟩
  filter_upwards [bits (d+2)] with k b
  let t := z^(p k)
  let a := strip (vals (B k) n z) v t (d+1) i
  have h := prefix_bound (E := E) h1 h2 (d+2) (hp k) I (B k) n J i (pattern k i) (b i)
  change ‖a + t^(d+1)*w - vals I n z i‖ ≤ _ at h
  have rp : 0 < r := (norm_nonneg _).trans_lt h1
  have mass0 : 0 ≤ mass r := tsum_nonneg fun j => by positivity
  have hpow : (‖z‖/r)^((d+2)*p k) ≤ ‖t‖^(d+1) := by
    unfold t
    rw [norm_pow,← pow_mul ‖z‖,Nat.mul_comm (p k),pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h3 _
  change ‖a - vals I n z i‖ ≤ (2*mass r + ‖w‖)*‖t‖^(d+1)
  have he : a - vals I n z i = (a+t^(d+1)*w-vals I n z i)-t^(d+1)*w := by ring
  rw [he,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h.trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))) ?_)
  rw [norm_mul,norm_pow,mul_comm]

end ShortB
