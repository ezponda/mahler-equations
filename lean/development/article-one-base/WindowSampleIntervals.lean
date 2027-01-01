import WindowGrowth

/-! A fixed family of separated multiplier cells inside a common
relative interval, for every residue of the full conductor. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

def multiplierUnit (k : ℕ) (v : ℕ) : ℕ := (2*k+1)*v

def multiplierLo {k : ℕ} (v : ℕ) (j : Fin k) : ℕ := multiplierUnit k v+2*j.val*v

def multiplierHi {k : ℕ} (v : ℕ) (j : Fin k) : ℕ := multiplierLo v j+v

theorem multiplierCellBounds {k v : ℕ} (j : Fin k) (u : ℕ)
    (hu : u ∈ Icc (multiplierLo v j) (multiplierHi v j)) :
    multiplierUnit k v ≤ u ∧ u ≤ 2*multiplierUnit k v := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hu
  refine ⟨(Nat.le_add_right _ _).trans lo,hi.trans ?_⟩
  have hj : 2*j.val+1 ≤ 2*k+1 := by omega
  calc
    multiplierHi v j = multiplierUnit k v+(2*j.val+1)*v := by
      unfold multiplierHi multiplierLo
      ring
    _ ≤ multiplierUnit k v+(2*k+1)*v :=
      Nat.add_le_add_left (Nat.mul_le_mul_right v hj) _
    _ = _ := by unfold multiplierUnit; omega

theorem multiplierCellSeparation {k v : ℕ} (i j : Fin k) (order : i < j)
    (u w : ℕ) (hu : u ∈ Icc (multiplierLo v i) (multiplierHi v i))
    (hw : w ∈ Icc (multiplierLo v j) (multiplierHi v j)) : u+v ≤ w := by
  apply (Nat.add_le_add_right (mem_Icc.mp hu).2 _).trans
  apply le_trans _ (mem_Icc.mp hw).1
  have hij : 2*i.val+2 ≤ 2*j.val := by omega
  calc
    multiplierHi v i+v = multiplierUnit k v+(2*i.val+2)*v := by
      unfold multiplierHi multiplierLo
      ring
    _ ≤ multiplierLo v j := Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

/-- All window multiplier cells are populated at once for each row
tuple. The target and the catalogue can vary throughout the same
tail, with the same number of separated choices in each unit class. -/
theorem geometricMultiplierGrid (S : Finset ℕ) (f n d k K r s : ℕ)
    (prime : ∀ p ∈ S, p.Prime) (hf : 0 < f) (hr : 1 < r) (hs : 1 < s) :
    ∀ᶠ h : ℕ in atTop, ∀ (Q : ℕ), 0 < Q → ∀ (H : Fin n → ℕ) (T : Finset ℕ),
      (∀ a ∈ T, a.primeFactors ⊆ S) →
      (∀ a ∈ T, 0 < a ∧ a < 2^(K*(h+1))) →
      ∃ u : {a : Fin f // a.val.Coprime f} → Fin k → ℕ,
        ∀ a j, u a j ∈ Icc (multiplierLo ((r^h)^2) j) (multiplierHi ((r^h)^2) j) ∧
          u a j ≡ a.val.val [MOD f] ∧ (∀ p ∈ S, ¬ p ∣ u a j) ∧
          ∀ e : Fin n → ℕ, (∀ i, e i ≤ d) → ∀ t ∈ T,
            (∀ v ∈ Icc 1 (r^h), u a j*Q ≠ (∑ i, e i*H i)+v*t) ∧
            (s^h ≤ t/t.gcd Q → ¬ u a j*Q ≡ (∑ i, e i*H i) [MOD t]) := by
  let A := {a : Fin f // a.val.Coprime f} × Fin k
  filter_upwards [geometricWindowSamples (ι := A) S f n d K 1 r s prime hf Nat.one_pos hr hs]
    with h select
  intro Q Qp H T smooth bound
  let v := (r^h)^2
  obtain ⟨u,read⟩ := select Q Qp H T smooth bound
    (fun p => multiplierLo v p.2) (fun p => multiplierHi v p.2) (fun p => p.1.val.val)
    (fun p => p.1.property)
    (fun p => by simp [multiplierHi,v])
  exact ⟨fun a j => u (a,j),fun a j => read (a,j)⟩

end ArticleI.Manuscript
