import Mixed.Definitions
namespace Mixed

variable {m n : Nat} {A : Type}

def fill (r : Rule m n A) (b : Edge m n A) :
    (i j : Nat) → i ≤ m → j ≤ n → A
  | 0, j, _, hj => b ⟨j, by omega⟩
  | i+1, 0, hi, _ => b ⟨n+i+1, by omega⟩
  | i+1, j+1, hi, hj =>
    r ⟨i, hi⟩ ⟨j, hj⟩ (fill r b i (j+1) (by omega) hj)
      (fill r b (i+1) j hi (by omega))
termination_by i j _ _ => i+j

def extend (r : Rule m n A) (b : Edge m n A) : Grid m n A :=
  fun i j => fill r b i j (by omega) (by omega)

theorem local_extend (r : Rule m n A) (b : Edge m n A) :
    Local r (extend r b) := by
  intro i j
  change fill r b (i.val+1) (j.val+1) _ _ = _
  rw [fill]
  rfl

theorem edge_extend (r : Rule m n A) (b : Edge m n A) :
    edge (extend r b) = b := by
  funext k
  unfold edge extend
  split
  · have aux : ∀ (t : Nat) (ht : t ≤ n), k.val = t → fill r b 0 t (by omega) ht = b k := by
      intro t ht he
      rw [fill]
      exact congrArg b (Fin.ext he.symm)
    exact aux k.val (by omega) rfl
  · have aux : ∀ (t : Nat) (ht : t ≤ m), k.val-n = t → fill r b t 0 ht (by omega) = b k := by
      intro t ht he
      cases t with
      | zero => omega
      | succ t =>
        rw [fill]
        exact congrArg b (Fin.ext (by simp; omega))
    exact aux _ (by omega) rfl

theorem recover (r : Rule m n A) (f : Grid m n A) (h : Local r f)
    (i j : Nat) (hi : i ≤ m) (hj : j ≤ n) :
    fill r (edge f) i j hi hj = f ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  match i, j with
  | 0, j => rw [fill]; simp [edge, hj]
  | i+1, 0 =>
    rw [fill]
    simp [edge, Nat.not_le.mpr (show n < n+i+1 by omega)]
    congr 1
    exact Fin.ext (by simp; omega)
  | i+1, j+1 =>
    rw [fill, recover r f h i (j+1), recover r f h (i+1) j]
    exact (h ⟨i, hi⟩ ⟨j, hj⟩).symm
termination_by i+j

theorem extend_edge (r : Rule m n A) (f : Grid m n A) (h : Local r f) :
    extend r (edge f) = f := by
  funext i j
  exact recover r f h i j (by omega) (by omega)

end Mixed
