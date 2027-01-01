import Lattices.Executable
/-! An independent bounded verifier. Its data path does not call Nat.find,
the termination theorem, or the reserve. Grids are searched by a finite loop. -/
namespace Cert

def checkDepth {k : ℕ} (a : Fin k → ℕ) (d : ℕ) : Bool :=
  decide (Hunt.ready k (bound a) (sample a) d)

def least (f : ℕ → Bool) : ℕ → Option ℕ
| 0 => if f 0 then some 0 else none
| t+1 =>
  match least f t with
  | some d => some d
  | none => if f (t+1) then some (t+1) else none

def bounded {k : ℕ} (a : Fin k → ℕ) (limit : ℕ) : Option ℕ :=
  (least (checkDepth a) limit).map fun d =>
    Nat.findGreatest (Hunt.pass k (bound a) (sample a) (2^d)) d

def replay (limit : ℕ) : (k : ℕ) → Option (Fin k → ℕ)
| 0 => some Fin.elim0
| k+1 => do
  let a ← replay limit k
  let p ← bounded a limit
  return Fin.snoc (α := fun _ => ℕ) a p

def runBound (k limit : ℕ) : Option ℕ :=
  (replay limit (k+1)).map fun a => a (Fin.last k)

lemma least_ok {f : ℕ → Bool} {d : ℕ} (yes : f d = true)
    (no : ∀ i < d, f i = false) (t : ℕ) :
    least f t = if d ≤ t then some d else none := by
  induction t with
  | zero =>
    by_cases h : d = 0
    · subst d; simp [least,yes]
    · simp [least,no 0 (by omega),h]
  | succ t ih =>
    rw [least,ih]
    by_cases h : d ≤ t
    · simp [h,Nat.le_succ_of_le h]
    by_cases e : d = t+1
    · subst d; simp [yes]
    simp [h,no _ (show t+1 < d by omega),show ¬d ≤ t+1 by omega]

lemma bounded_spec {k : ℕ} (a : Fin k → ℕ) (limit : ℕ) :
    bounded a limit =
    if Hunt.depth k (bound a) (sample a) ≤ limit then some (next a) else none := by
  let d := Hunt.depth k (bound a) (sample a)
  have yes : checkDepth a d = true :=
    decide_eq_true (Nat.find_spec (Hunt.termination k (bound a) (sample a)))
  have no : ∀ i < d, checkDepth a i = false := fun i hi =>
    decide_eq_false (Nat.find_min (Hunt.termination k (bound a) (sample a)) hi)
  rw [bounded,least_ok yes no]
  change _ = if d ≤ limit then _ else _
  split <;> rfl

theorem replay_sound {k limit : ℕ} {a : Fin k → ℕ}
    (h : replay limit k = some a) : a = history k := by
  induction k with
  | zero =>
    rw [replay] at h
    exact (Option.some.inj h).symm
  | succ k ih =>
    rw [replay] at h
    cases e : replay limit k with
    | none => simp [e] at h
    | some b =>
      have := ih e
      subst b
      rw [e] at h
      change (bounded (history k) limit >>= fun p =>
        some (Fin.snoc (α := fun _ => ℕ) (history k) p)) = some a at h
      rw [bounded_spec] at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction

open Filter in
theorem replay_total (k : ℕ) : ∀ᶠ limit in atTop, replay limit k = some (history k) := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [ih,eventually_ge_atTop (Hunt.depth k (bound (history k))
      (sample (history k)))] with t h ht
    rw [replay,h]
    change (bounded (history k) t >>= fun p =>
      some (Fin.snoc (α := fun _ => ℕ) (history k) p)) = _
    rw [bounded_spec,if_pos ht]
    rfl

theorem bounded_graph (k p : ℕ) : (∃ limit, runBound k limit = some p) ↔ p = reserve k := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨a,ha,hp⟩ := Option.map_eq_some_iff.mp h
    rw [replay_sound ha] at hp
    exact hp.symm.trans (trace (k+1) (Fin.last k))
  · rintro rfl
    obtain ⟨t,h⟩ := (replay_total (k+1)).exists
    exact ⟨t,Option.map_eq_some_iff.mpr ⟨_,h,trace (k+1) (Fin.last k)⟩⟩
/-- A single finite computation with a depth budget. For every index
there is a budget above which every run returns the specified prime. -/
theorem effective_reserve :
    Lattice.Article reserve ∧ ∀ k : ℕ, ∃ d : ℕ, ∀ t ≥ d, runBound k t = some (reserve k) := by
  refine ⟨article,fun k => ?_⟩
  obtain ⟨d,h⟩ := Filter.eventually_atTop.mp (replay_total (k+1))
  exact ⟨d,fun t ht => Option.map_eq_some_iff.mpr ⟨_,h t ht,trace (k+1) (Fin.last k)⟩⟩
end Cert
