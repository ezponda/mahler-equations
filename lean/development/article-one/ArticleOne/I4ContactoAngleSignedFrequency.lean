import ArticleOne.I4ContactoAngleRayCommon
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

/-- Eliminate the exact support after the determinant argument, which needs
a nonzero coefficient at each column. -/
theorem signedFrequency {ι : Type} [Fintype ι] (R : ι → ℕ) {C : ℕ} {δ θ : ℝ}
    (exactSupport : ∀ I : Finset ι, ∀ c : Option ↥I → ℤ,
      (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) →
      ∀ k : ℤ, δ < |θ*((c none:ℝ)+∑ i : ↥I, (c (some i):ℝ)*R i.val)-k|)
    (h : ℤ) (c : ι → ℤ) (hh : h ≠ 0) (hb : h.natAbs ≤ C)
    (cb : ∀ i, (c i).natAbs ≤ C) (k : ℤ) :
    δ < |((h + ∑ i, c i*(R i:ℤ):ℤ):ℝ)*θ-k| := by
  let I := univ.filter (fun i => c i ≠ 0)
  let a : Option ↥I → ℤ := fun i => Option.elim i h (fun j => c j.val)
  have ha (i : Option ↥I) : a i ≠ 0 ∧ (a i).natAbs ≤ C := by
    cases i with
    | none => exact ⟨hh,hb⟩
    | some j => exact ⟨(mem_filter.mp j.property).2,cb j.val⟩
  have eq : ∑ i : ↥I, (a (some i):ℝ)*R i.val = ∑ i, (c i:ℝ)*R i := by
    change ∑ i ∈ I.attach, (c i.val:ℝ)*R i.val = ∑ i, (c i:ℝ)*R i
    rw [sum_attach I (fun i => (c i:ℝ)*R i)]
    unfold I
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases e : c i = 0 <;> simp [e]
  have z := exactSupport I a ha k
  rw [eq] at z
  push_cast
  rwa [mul_comm]
