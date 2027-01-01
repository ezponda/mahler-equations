import Lattices.Programme
import Lattices.Conclusion

namespace Cert
open Filter Topology ArticleI ShortB MvPolynomial
abbrev Batch (k : ℕ) := Fin k × Rows k
def sample {k : ℕ} (a : Fin k → ℕ) (t : ℕ) (i : Batch k) : ℚ :=
  mag (run a i.2 k i.1.val (t+1))

def bound {k : ℕ} (a : Fin k → ℕ) := k * Finset.univ.sup a
def next {k : ℕ} (a : Fin k → ℕ) := Hunt.select k (bound a) (sample a)
def history : (k : ℕ) → Fin k → ℕ
| 0 => Fin.elim0
| k+1 => Fin.snoc (α := fun _ => ℕ) (history k) (next (history k))

def reserve (k : ℕ) : ℕ := next (history k)

lemma trace (k : ℕ) (i : Fin k) : history k i = reserve i.val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    induction i using Fin.lastCases with
    | last => rw [history, Fin.snoc_last]; rfl
    | cast j => rw [history,Fin.snoc_castSucc]; exact ih j

theorem primes (k : ℕ) : (reserve k).Prime :=
  (Hunt.cert k (bound (history k)) (sample (history k))).2.1
theorem growth (k : ℕ) : (k+1)*reserve k < reserve (k+1) := by
  have h := (Hunt.cert (k+1) (bound (history (k+1))) (sample (history (k+1)))).1
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_left
  rw [← show history (k+1) (Fin.last k) = reserve k from trace _ _]
  exact Finset.le_sup (f := history (k+1)) (Finset.mem_univ _)

theorem mono : StrictMono reserve := strictMono_nat_of_lt_succ fun k =>
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (growth k)


lemma envelopes {r : ℝ} (pos : 0 < r) (lt : r < 1) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ k in atTop, (Hunt.lo k:ℝ)^(reserve k) ≤ m⁻¹ * r^(reserve k) ∧
                   m * r^(reserve k) ≤ (Hunt.hi k:ℝ)^(reserve k) := by
  obtain ⟨l,hl,lr⟩ := exists_between pos
  obtain ⟨u,ru,hu⟩ := exists_between lt
  have up := pos.trans ru
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hl pos).le
    ((div_lt_one pos).mpr lr)).comp mono.tendsto_atTop
  have large := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos pos up).le
    ((div_lt_one up).mpr ru)).comp mono.tendsto_atTop
  have left : Tendsto (fun k => (Hunt.lo k:ℝ)) atTop (𝓝 0) :=
    Hunt.err_limit.comp (tendsto_add_atTop_nat 1)
  have right : Tendsto (fun k => (Hunt.hi k:ℝ)) atTop (𝓝 1) := by
    simpa [Hunt.hi] using left.const_sub 1
  filter_upwards [left.eventually_lt_const hl,right.eventually_const_lt hu,
    small.eventually_lt_const (inv_pos.mpr hm),
    large.eventually_lt_const (inv_pos.mpr hm)] with k a b c d
  change (l/r)^reserve k < m⁻¹ at c
  change (r/u)^reserve k < m⁻¹ at d
  rw [div_pow,div_lt_iff₀ (pow_pos pos _)] at c
  rw [div_pow,div_lt_iff₀ (pow_pos up _),← div_eq_inv_mul,lt_div_iff₀ hm,mul_comm] at d
  exact ⟨le_trans (pow_le_pow_left₀ (Hunt.endpoints k).1.le a.le _) c.le,
    d.le.trans (pow_le_pow_left₀ up.le b.le _)⟩


lemma accuracy (t : ℕ) : 2 * tol (t+1) ≤ (Hunt.err t:ℝ) := by
  rw [half,show 2 * (tol t / 2) = tol t by ring,Hunt.err,tol,one_div,inv_pow]
  push_cast
  have h : (t:ℝ)+1 ≤ (2:ℝ)^t := by
    exact_mod_cast (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) h

lemma comparison {a : Name} {x : ℂ} (ha : Rep a x) (t : ℕ) :
    ‖x‖ ≤ (mag (a (t+1)):ℝ) + (Hunt.err t:ℝ) ∧
    (mag (a (t+1)):ℝ) ≤ 2 * ‖x‖ + (Hunt.err t:ℝ) := by
  have b := norm_le_norm_sub_add x (val (a (t+1)))
  rw [norm_sub_rev] at b
  constructor
  · linarith [major (a (t+1)),ha (t+1),positive (t+1),accuracy t]
  · linarith [minor (a (t+1)),ha (t+1),accuracy t,norm_le_norm_sub_add (val (a (t+1))) x]

theorem outside {k : ℕ} {a : Fin k → ℕ} {x : ℂ} (i : Batch k)
    (code : Rep (run a i.2 k i.1.val) x) :
    ‖x‖ < (Hunt.lo k:ℝ)^next a ∨ (Hunt.hi k:ℝ)^next a < 2 * ‖x‖ := by
  let t := Hunt.precision k (bound a) (sample a)
  have h : sample a t i + Hunt.err t < Hunt.lo k^next a ∨
      Hunt.hi k^next a + Hunt.err t < sample a t i := (Hunt.cert k (bound a) (sample a)).2.2 i
  have q : ‖x‖ ≤ (sample a t i:ℝ) + (Hunt.err t:ℝ) ∧
      (sample a t i:ℝ) ≤ 2 * ‖x‖ + (Hunt.err t:ℝ) := comparison code t
  rcases h with g|g
  · exact Or.inl (q.1.trans_lt (by exact_mod_cast g))
  · have u : (Hunt.hi k:ℝ)^next a + (Hunt.err t:ℝ) < (sample a t i:ℝ) := by exact_mod_cast g
    exact Or.inr (lt_of_add_lt_add_right (u.trans_le q.2))

theorem tested {α : K} (ha : InDisc α) : Testing (Lattice.F α) reserve (embed α) := by
  classical
  intro w I n ok _ P d m hd hm
  let B := fun i => (ok i).2.toFinset
  obtain ⟨j,s,h⟩ := poly_code ha B n P
  have pos := pow_pos (norm_pos_iff.mpr (Lattice.Joint.nz ⟨α,ha⟩)) d
  have lt := pow_lt_one₀ (norm_nonneg _) ha.2 hd.ne'
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  filter_upwards [eventually_gt_atTop j,eventually_ge_atTop s,eventually_ge_atTop w,
    envelopes pos lt pm,envelopes pos lt (show 0 < 2*(m:ℝ) by positivity)] with k hj hs hw l u
  let b : Rows k := fun i v => if hi : i.val < w then
    decide (reserve v.val ∈ I ⟨i.val,hi⟩) else false
  let idx : Batch k := (⟨j,hj⟩,b)
  have pass := outside (a := history k) idx (h k hs (history k) b)
  have bits (i : Fin w) : rowAt b i.val = fun v => decide (reserve v.val ∈ I i) := by
    funext v
    have e : i.val < k := i.isLt.trans_le hw
    simp [rowAt,b,e,i.isLt]
  have eq : (fun i : Fin w => background (history k) (B i) (rowAt b i.val)) =
      (fun i => prior reserve (I i) k) := by
    rw [show history k = fun i => reserve i.val from funext (trace k)]
    funext i
    rw [bits]
    exact read_bits mono _ (ok i) _
  dsimp only at pass
  rw [eq] at pass
  rw [norm_pow,← pow_mul,Nat.mul_comm,pow_mul]
  rcases pass with e|e
  · exact Or.inl (e.trans_le l.1)
  · right
    have q := u.2.trans_lt e
    rw [mul_assoc] at q
    exact lt_of_mul_lt_mul_left q (by norm_num)

theorem free {α : K} (ha : InDisc α) :
    Free (Lattice.F α) reserve (embed α) :=
  free_of_tests primes mono growth (Lattice.Joint.nz ⟨α,ha⟩) ha.2 (tested ha)

theorem article : Lattice.Article reserve :=
  Lattice.finish mono primes (fun _ ha => free ha)
theorem theoremB : Lattice.B reserve := article.2.2.1
theorem rank_and_ideal {α : K} (ha : InDisc α) :
    Lattice.MixedAt reserve α := Lattice.eq23 ha (free ha)
end Cert
