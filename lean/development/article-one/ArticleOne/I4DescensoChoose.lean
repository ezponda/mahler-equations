import ArticleOne.I4DescensoRegroup
namespace I4Descenso
open PowerSeries Finset
noncomputable section
variable {N x w : ℕ}

theorem splitWindow (p m : PS)
    (sep : ∀ n, x-w ≤ n → n ≤ x+w → ∀ i ≤ n, coeff i p ≠ 0 → coeff (n-i) m ≠ 0 → i = x) :
    Copies x w (p*m) (coeff x p • m) := by
  refine collect x w _ _ (fun (_ : Unit) i => coeff i p) (fun _ i => coeff i m) ?_ ?_ ?_
  · intro n
    rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  · intro n _
    simp [smul_eq_mul]
  · exact fun n lo hi _ => sep n lo hi

def block {I : Type} (s : Slots N) (A : Fin N → Finset I)
    (f : Fin N → I → PS) := ∏ k ∈ s, ∑ a ∈ A k, f k a

def selected {I : Type} (s : Slots N) (b : Fin N → Option I)
    (f : Fin N → I → PS) := ∏ k ∈ s, (b k).elim (0:PS) (f k)

def Valid {I : Type} (s : Slots N) (A : Fin N → Finset I) (b : Fin N → Option I) :=
  ∀ k ∈ s, ∃ a ∈ A k, b k = some a

theorem choosePair {I : Type} (s t : Slots N) (A M : Fin N → Finset I)
    (f : Fin N → I → PS) (jp jm : PS)
    (sep : ∀ b c, Valid s A b → Valid t M c →
      ∀ n, x-w ≤ n → n ≤ x+w → ∀ i ≤ n, coeff i (jp * selected s b f) ≠ 0 →
        coeff (n-i) (jm * selected t c f) ≠ 0 → i = x) :
    Copies x w ((jp * block s A f) * (jm * block t M f))
      (coeff x (jp * block s A f) • (jm * block t M f)) := by
  apply splitWindow
  intro n lo hi i le p m
  obtain ⟨b,hb,hp⟩ := pick s A f jp i p
  obtain ⟨c,hc,hm⟩ := pick t M f jm (n-i) m
  exact sep b c hb hc n lo hi i le hp hm

theorem highSum {I : Type} (A : Finset I) (f : I → PS)
    (h : ∀ a ∈ A, ∀ n, coeff n (f a) ≠ 0 → w < n) :
    ∀ n, coeff n (∑ a ∈ A, f a) ≠ 0 → w < n := by
  intro n nz
  rw [map_sum] at nz
  obtain ⟨a,ha,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact h a ha n ne

theorem highProduct (s : Slots N) (f : Fin N → PS)
    (h : ∀ k ∈ s, ∀ n, coeff n (f k) ≠ 0 → n ≠ 0 → w < n) :
    ∀ n, coeff n (∏ k ∈ s, f k) ≠ 0 → n ≠ 0 → w < n := by
  intro n nz ne
  obtain ⟨a,eq,nonzero⟩ := extract s f n nz
  obtain ⟨k,hk,ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ s, a k ≠ 0 by rwa [eq])
  exact (h k hk _ (nonzero k hk) ha).trans_le ((single_le_sum (f := a)
    (fun _ _ => Nat.zero_le _) hk).trans_eq eq)

end
end I4Descenso
