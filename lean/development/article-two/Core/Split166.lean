import Core.Entry166
import Core.Index166
import Core.Bottom166
noncomputable section
namespace II166
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II164 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable (t : Data l q I G) (d : Pair l j T J)
def portion (w : Setup C q) (c : I) (m n : ℕ) (b : Rect d.P d.Q)
    (Y : Rect d.P d.Q → ℕ → O C) (e : ↥(alphabet t c)) :=
  ∑ z : Rect d.P d.Q, ∑ k : Fin (J+1),
    coef (q*e.val) (coeffRow t d w c m e b z) n k.val * Y z k.val

omit [CharP C l] in
theorem splitSum (c : I) (m n : ℕ) (hn : n ≤ J) (b : Rect d.P d.Q)
    (Y : Rect d.P d.Q → ℕ → O C) :
    (∑ e : Terms t d c n, if e.1.val = 1 ∨ e.1.val = l then
      II155.i C (atSite C l j m (factor t d c n b e)) *
        (if e.1.val = l then (Y e.2.1 e.2.2.2.val)^l else Y e.2.1 e.2.2.2.val) else 0) =
    portion t d w c m n b Y (short t c) +
    portion t d w c m n b (fun z k => (Y z k)^l) (far t c) := by
  let f (e : ↥(alphabet t c)) :=
    if e.val = 1 ∨ e.val = l then
      portion t d w c m n b (fun z k => if e.val = l then (Y z k)^l else Y z k) e else 0
  trans ∑ e, f e
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_prod_type]
    by_cases h : e.val = 1 ∨ e.val = l
    · simp only [f,h,ite_true,portion]
      apply sum_congr rfl
      intro z _
      exact entry w t d c m n e b z (fun k => if e.val = l then (Y z k)^l else Y z k) hn
    · simp [f,h]
  · have ne : short t c ≠ far t c := fun e => hp.out.ne_one (congrArg Subtype.val e.symm)
    rw [← sum_subset (subset_univ ({short t c,far t c} : Finset _)) (f:=f)]
    · rw [sum_pair ne]
      simp [f,short,far,hp.out.ne_one.symm]
    · intro e _ he
      apply ite_eq_right
      rintro (h|h)
      · exact he (mem_insert.mpr (.inl (Subtype.ext h)))
      · exact he (mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext h))))

theorem shortPortion (c : I) (m n : ℕ) (b : Rect d.P d.Q)
    (Y : Rect d.P d.Q → ℕ → O C) (zero : ∀ z, z.2.val < b.2.val → ∀ k, Y z k = 0) :
    portion t d w c m n b Y (short t c) =
      ∑ k : Fin (J+1), coef q (atOrder w m (t.A c)) n k.val * Y b k.val := by
  unfold portion
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · rw [headRow w t d c m b b le_rfl,ite_eq_left rfl]
    simp [short]
  · intro z _ h
    by_cases hz : b.2.val ≤ z.2.val
    · rw [headRow w t d c m b z hz,ite_eq_right h.symm]
      simp [coef]
    · simp [zero z (lt_of_not_ge hz)]

theorem farPortion (c : I) (m n : ℕ) (b : Rect d.P d.Q)
    (Y : Rect d.P d.Q → ℕ → O C) :
    portion t d w c m n b Y (far t c) =
      ∑ k : Fin (J+1), coef (q*l) (atOrder w m (t.B c)) n k.val *
        ∑ v, U d w b.1 v * Y (v,b.2) k.val := by
  unfold portion
  rw [Fintype.sum_prod_type]
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin (J+1))))]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single_of_mem b.2 (mem_univ _)]
  · apply sum_congr rfl
    intro k _
    simp only [coef,tailRow,sum_mul]
    apply sum_congr rfl
    intro e _
    change (if k.val ≤ e.val.2 then U d w b.1 v * atOrder w m (t.B c) e.val.1 *
        (II159.bin (q*l) e.val.2 k.val : O C) else 0) * _ = _
    split <;> ring
  · intro u _ hu
    simp [coef,tailRow,hu.symm]

end II166
