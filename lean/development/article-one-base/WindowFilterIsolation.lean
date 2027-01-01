import WindowNearCarries

/-! Local exclusions on labelled filter positions. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- CRT at one prime makes each positive filter degree a unit there,
independently of the valuation of its box. -/
theorem windowFilterDegreeUnit {p N H e : ℕ} (prime : p.Prime)
    (congruence : e * (H / p^H.factorization p) ≡ 1 [MOD p^(N+1)]) :
    ¬ p ∣ e := by
  intro hd
  have pm : p ∣ p^(N+1) := by
    rw [pow_succ]
    exact dvd_mul_left _ _
  have bad := (congruence.dvd_iff pm).mp (dvd_mul_of_dvd_left hd _)
  exact prime.not_dvd_one bad

/-- A target dividing a conductor times a sum of active shifts excludes
all labelled positions with a sufficiently deficient coordinate. This
retains separate labels for equal values of the box sizes. -/
theorem windowRestrictActivePositions {I : Type} (S : Alphabet) (hs : PrimeSet S)
    (a : S →₀ ℕ) (N f : ℕ) (hf : f ≠ 0) (active allowed : Finset I)
    (H e : I → ℕ) (P : I → Polynomial ℤ) (length : active.card ≤ N)
    (positive : ∀ i ∈ active, 0 < H i)
    (support : ∀ i ∈ active, e i ∈ (P i).support ∧ e i ≠ 0)
    (residues : ∀ (p : S) i, i ∈ active → ∀ t ∈ (P i).support, t ≠ 0 →
      t * (H i / p.val^(H i).factorization p.val) ≡ 1 [MOD p.val^(N+1)])
    (deficient : ∀ i ∈ active, i ∉ allowed →
      ∃ p : S, (H i).factorization p.val + f.factorization p.val + N < a p)
    (divides : index S a ∣ f * ∑ i ∈ active, e i * H i) :
    active ⊆ allowed := by
  intro i hi
  by_contra outside
  obtain ⟨p,hp⟩ := deficient i hi outside
  let l := active.toList
  have inSet : ∀ j, j ∈ l ↔ j ∈ active := fun _ => mem_toList
  have equality : (l.map fun j => e j * H j).sum = ∑ j ∈ active, e j * H j := by
    simp [l]
  have bd := windowExcludeDeficientBox p.val N (index S a) f (hs p p.property)
    (indexPos hs a).ne' hf l (by simpa [l] using length) H e P
    (fun j hj => positive j ((inSet j).mp hj))
    (fun j hj => support j ((inSet j).mp hj))
    (fun j hj => residues p j ((inSet j).mp hj))
    (by simpa only [equality] using divides) i ((inSet i).mpr hi)
  rw [indexFactor hs] at bd
  exact hp.not_ge bd

end ArticleI.Manuscript
