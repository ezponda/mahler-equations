import Core.Rows154
namespace II154
open II105 II106 II107 II108 II150 II151 II153 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
omit [CharZero K] in
theorem pinned (g : Grid t j u M J) (k : Fin m) (a : Box J v w) (i : Fin g.columns.dim)
    (h : idAt g i = (key (u k),coord a)) :
    PowerSeries.expand (l^(g.columns.index i).2.val) (pow_ne_zero _ hp.out.ne_zero)
        (PowerSeries.map (II119.base l j).subtype (argument g.columns (g.columns.index i).1)) =
    PowerSeries.expand (lab (u k)) (u k).property.1.ne' (PowerSeries.mk fun n : ℕ =>
      (n.choose a.1.val : K) * (PowerSeries.coeff (R := II119.base l j) n
        (g.par.raw (blk (u k)) a.2.1.val a.2.2.val) : K)) := by
  simp only [idAt,key,coord,Prod.mk.injEq] at h
  obtain ⟨⟨b,e⟩,r,s,d⟩ := h
  rw [argument,PowerSeries.map_expand,← PowerSeries.expand_mul]
  have z := (mul_comm _ _).trans e
  congr 1
  · congr 1
  · ext n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_mul,map_natCast,b,r,s,d]
    rfl
omit [CharZero K] in
theorem support (g : Grid t j u M J) (pin : Fin m → Box J v w → Fin g.columns.dim)
    (A : Fin m → Box J v w → K)
    (h : ∀ k a, idAt g (pin k a) = (key (u k),coord a)) :
    ∀ k i, mat pin A k i ≠ 0 →
      g.columns.block (g.columns.index i).1 = blk (u k) ∧
      lab (u k) = g.columns.site (g.columns.index i).1 * l^(g.columns.index i).2.val := by
  intro k i hi
  by_contra hn
  apply hi
  apply sum_eq_zero
  intro a _
  split
  · rename_i e
    have H := h k a
    rw [e] at H
    simp only [idAt,key,coord,Prod.mk.injEq] at H
    exact False.elim (hn ⟨H.1.1,H.1.2.symm⟩)
  · rfl
