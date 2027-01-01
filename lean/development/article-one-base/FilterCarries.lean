import FilterMultiplicity
import Solution

/-! Tied valuations for the positive support of the interpolated filters. -/
noncomputable section
namespace ArticleI.Manuscript
open Polynomial
open scoped Classical

/-- Normalizing by the least active valuation puts the actual shifts in the
finite carry theorem. Its divisibility formulation also covers equal sizes. -/
theorem tiedFilterShifts {ι : Type} (p N v : ℕ) (prime : p.Prime)
    (active : List ι) (length : active.length ≤ N)
    (H e : ι → ℕ) (P : ι → Polynomial ℤ)
    (positive : ∀ i ∈ active, 0 < H i)
    (support : ∀ i ∈ active, e i ∈ (P i).support ∧ e i ≠ 0)
    (residues : ∀ i ∈ active, ∀ d ∈ (P i).support, d ≠ 0 →
      d * (H i / p^(H i).factorization p) ≡ 1 [MOD p^(N+1)])
    (minval : ∀ i ∈ active, v ≤ (H i).factorization p)
    (attained : ∃ i ∈ active, (H i).factorization p = v) :
    p^v ∣ (active.map fun i => e i * H i).sum ∧
      ∀ k, p^(v+k) ∣ (active.map fun i => e i * H i).sum →
        k*(p-1)+1 ≤ active.length := by
  let row : ι → ℕ × ℕ := fun i =>
    ((H i).factorization p-v,e i*(H i / p^(H i).factorization p))
  let rows := active.map row
  have shift (i : ι) (hi : i ∈ active) :
      e i * H i = p^v * (p^(row i).1 * (row i).2) := by
    have d : p^(H i).factorization p ∣ H i :=
      (prime.pow_dvd_iff_le_factorization (positive i hi).ne').mpr le_rfl
    have hmul := Nat.mul_div_cancel' d
    calc
      e i * H i = e i * (p^(H i).factorization p * (H i / p^(H i).factorization p)) := by
        rw [hmul]
      _ = p^v * (p^(row i).1 * (row i).2) := by
        dsimp [row]
        have power : p^v * p^((H i).factorization p-v) = p^(H i).factorization p := by
          rw [← pow_add, Nat.add_sub_of_le (minval i hi)]
        rw [← power]
        ac_rfl
  have eq : (active.map fun i => e i * H i).sum = p^v * Mixed.shifted p rows := by
    simp only [rows,Mixed.shifted,List.map_map,Function.comp_def,← List.sum_map_mul_left]
    congr 1
    have mapEq (l : List ι) (ok : ∀ i ∈ l, e i * H i = p^v * (p^(row i).1 * (row i).2)) :
        (l.map fun i => e i * H i) = l.map fun i => p^v * (p^(row i).1 * (row i).2) := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.map_cons]
        rw [ok i (by simp), ih (fun j hj => ok j (by simp [hj]))]
    exact mapEq active shift
  rw [eq]
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro k d
  rw [pow_add] at d
  have dsmall := Nat.dvd_of_mul_dvd_mul_left (pow_pos prime.pos _) d
  have z : 0 ∈ rows.map Prod.fst := by
    obtain ⟨i,hi,hv⟩ := attained
    exact List.mem_map.mpr ⟨row i,List.mem_map.mpr ⟨i,hi,rfl⟩,by simp [row,hv]⟩
  have u (t : ℕ × ℕ) (ht : t ∈ rows) : ∃ c : ℕ, t.2 = 1 + p^(N+1)*c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have mod := residues i hi (e i) (support i hi).1 (support i hi).2
    have large : 1 < p^(N+1) := one_lt_pow₀ prime.one_lt (by omega)
    have h : (row i).2 % p^(N+1) = 1 := by
      exact (show (row i).2 % p^(N+1) = 1 % p^(N+1) from mod).trans (Nat.mod_eq_of_lt large)
    exact ⟨(row i).2 / p^(N+1),by simpa only [h] using (Nat.mod_add_div (row i).2 (p^(N+1))).symm⟩
  simpa only [rows,List.length_map] using
    Solution.carry p N k rows prime.two_le (by simpa [rows] using length) z u dsmall

end ArticleI.Manuscript
