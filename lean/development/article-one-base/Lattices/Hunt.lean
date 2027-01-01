import Lattices.Schedule

/-! A total search with rational tests. The records need not be names.
At one common precision, each record excludes at most one separated block. -/
namespace Hunt
open Filter Topology

theorem blocks {A : Type} (s : Finset A) {L U : ℝ} (l : 0 < L)
    (l1 : L ≤ 1) (u : 0 ≤ U) (u1 : U < 1) (B : ℕ) :
    ∃ (M : ℕ) (e : ℝ), 0 < e ∧ ∀ y : A → ℝ, ∃ p : ℕ, p ≤ M ∧
      B < p ∧ p.Prime ∧ ∀ i ∈ s, y i + e < L^p ∨ U^p + e < y i := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨p,1,one_pos,fun _ => ⟨p,le_rfl,hp,pr,by simp⟩⟩
  | @insert a s _ ih =>
    obtain ⟨M,e,he,h⟩ := ih B
    obtain ⟨D,hD⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one u u1).eventually_lt_const (pow_pos l M))
    let F := max B D
    have gap : U^F < L^M := hD F (le_max_right _ _)
    obtain ⟨N,f,hf,g⟩ := ih F
    let r := min (min e f) ((L^M-U^F)/3)
    have er : r ≤ e := (min_le_left _ _).trans (min_le_left _ _)
    have fr : r ≤ f := (min_le_left _ _).trans (min_le_right _ _)
    have gr : r ≤ (L^M-U^F)/3 := min_le_right _ _
    refine ⟨max M N,r,lt_min (lt_min he hf) (by linarith),fun y => ?_⟩
    by_cases small : y a + r < L^M
    · obtain ⟨p,hp,bp,pr,t⟩ := h y
      refine ⟨p,le_max_of_le_left hp,bp,pr,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hs
      · exact Or.inl (small.trans_le (pow_le_pow_of_le_one l.le l1 hp))
      · exact (t i hs).imp (fun a => by linarith) (fun a => by linarith)
    · obtain ⟨p,hp,bp,pr,t⟩ := g y
      refine ⟨p,le_max_of_le_right hp,lt_of_le_of_lt (le_max_left _ _) bp,pr,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hs
      · have := pow_le_pow_of_le_one u u1.le bp.le
        exact Or.inr (by linarith)
      · exact (t i hs).imp (fun a => by linarith) (fun a => by linarith)

def err (t : ℕ) : ℚ := 1 / ((t:ℚ)+1)
def lo (k : ℕ) : ℚ := err (k+1)
def hi (k : ℕ) : ℚ := 1 - lo k

lemma endpoints (k : ℕ) :
    0 < (lo k : ℝ) ∧ (lo k : ℝ) ≤ 1 ∧ 0 ≤ (hi k : ℝ) ∧ (hi k : ℝ) < 1 := by
  unfold hi lo err
  push_cast
  have h : (0:ℝ) < 1 / ((k:ℝ)+1+1) := by positivity
  have a : (1:ℝ) / ((k:ℝ)+1+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨h,a,by linarith,by linarith⟩

lemma err_limit : Tendsto (fun t => (err t : ℝ)) atTop (𝓝 0) := by
  simpa [err] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

variable {A : Type} [Fintype A] (k B : ℕ) (rec : ℕ → A → ℚ)
def pass (t p : ℕ) : Prop :=
  B < p ∧ p.Prime ∧ ∀ i, rec t i + err t < lo k ^ p ∨ hi k ^ p + err t < rec t i

instance decPass (t p : ℕ) : Decidable (pass k B rec t p) := by
  unfold pass
  infer_instance

def ready (t : ℕ) : Prop := ∃ p : Fin (t+1), pass k B rec (2^t) p.val

instance decReady (t : ℕ) : Decidable (ready k B rec t) := by
  unfold ready
  infer_instance

theorem termination : ∃ t, ready k B rec t := by
  obtain ⟨l,l1,u,u1⟩ := endpoints k
  obtain ⟨M,e,he,h⟩ := blocks (Finset.univ : Finset A) l l1 u u1 B
  obtain ⟨t,ht,et⟩ := ((eventually_ge_atTop M).and ((err_limit.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))).eventually_lt_const he)).exists
  obtain ⟨p,hp,bp,pr,tst⟩ := h (fun i => (rec (2^t) i : ℝ))
  change (err (2^t):ℝ) < e at et
  refine ⟨t,⟨p,by omega⟩,bp,pr,fun i => ?_⟩
  change rec (2^t) i + err (2^t) < lo k ^ p ∨ hi k ^ p + err (2^t) < rec (2^t) i
  rcases tst i (Finset.mem_univ _) with a|a
  · left
    exact_mod_cast (show (rec (2^t) i:ℝ) + (err (2^t):ℝ) < (lo k:ℝ)^p by linarith)
  · right
    exact_mod_cast (show (hi k:ℝ)^p + (err (2^t):ℝ) < (rec (2^t) i:ℝ) by linarith)

def depth := Nat.find (termination k B rec)
def precision := 2 ^ depth k B rec
def select := Nat.findGreatest (pass k B rec (precision k B rec)) (depth k B rec)

theorem cert : pass k B rec (precision k B rec) (select k B rec) := by
  have h : ready k B rec (depth k B rec) := Nat.find_spec (termination k B rec)
  obtain ⟨p,hp⟩ := h
  exact Nat.findGreatest_spec (Nat.le_of_lt_succ p.isLt) hp

theorem avoid (i : A) (y : ℝ)
    (h : |y - (rec (precision k B rec) i : ℝ)| ≤ (err (precision k B rec):ℝ)) :
    y < (lo k:ℝ)^(select k B rec) ∨ (hi k:ℝ)^(select k B rec) < y := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rcases (cert k B rec).2.2 i with z|z
  · have c : (rec (precision k B rec) i : ℝ) + (err (precision k B rec):ℝ) <
        (lo k:ℝ)^(select k B rec) := by exact_mod_cast z
    left; linarith
  · have c : (hi k:ℝ)^(select k B rec) + (err (precision k B rec):ℝ) <
        (rec (precision k B rec) i : ℝ) := by exact_mod_cast z
    right; linarith
end Hunt
