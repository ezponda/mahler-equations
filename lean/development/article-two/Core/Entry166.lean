import Core.Parts166
import Core.Coeff166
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

abbrev Slice (n : ℕ) := Σ a : ↥(antidiagonal n), ↥(range (a.val.2+1))

theorem regroup {Ω : Type} [Field Ω] (q n : ℕ) (H Y : ℕ → Ω) (hn : n ≤ J) :
    (∑ e : Slice n, H e.1.val.1 * (II159.bin q e.1.val.2 e.2.val : Ω) * Y e.2.val) =
    ∑ k : Fin (J+1), coef q H n k.val * Y k.val := by
  simp only [Slice,Fintype.sum_sigma,coef,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin (J+1))))]
  apply sum_congr rfl
  intro e _
  have he := mem_antidiagonal.mp e.property
  let f (k : ℕ) := H e.val.1 * (II159.bin q e.val.2 k : Ω) * Y k
  calc
    _ = ∑ k ∈ range (e.val.2+1), f k := by
      exact Finset.sum_coe_sort _ f
    _ = ∑ k ∈ range (J+1), if k ≤ e.val.2 then f k else 0 := by
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter,mem_range]
      omega
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro k _
      split <;> simp [f]

variable (t : Data l q I G) (d : Pair l j T J)
def coeffRow (w : Setup C q) (c : I) (m : ℕ) (e : ↥(alphabet t c))
    (b z : Rect d.P d.Q) (n : ℕ) :=
  (part n ((II159.poly j d.P d.Q t c e b z).map (redCoeffs l j C))).eval₂ w.world.c (w.world.x^m)

omit [CharP C l] in
theorem entry (c : I) (m n : ℕ) (e : ↥(alphabet t c)) (b z : Rect d.P d.Q)
    (Y : ℕ → O C) (hn : n ≤ J) :
    (∑ u : Slice n, II155.i C (atSite C l j m (factor t d c n b (e,z,u))) * Y u.2.val) =
    ∑ k : Fin (J+1), coef (q*e.val) (coeffRow t d w c m e b z) n k.val * Y k.val := by
  rw [← regroup _ _ _ _ hn]
  apply sum_congr rfl
  intro u _
  unfold factor
  rw [show ∀ (p : Polynomial (base l j)) (b : ℤ),
      atSite C l j m (p * Polynomial.C (b : base l j)) = atSite C l j m p * b by
        intros; unfold atSite; rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.eval₂_mul,Polynomial.eval₂_C,map_intCast,map_intCast],map_mul,map_intCast,sitePart]
  rfl

def U (w : Setup C q) (i k : Fin d.P.natDegree) :=
  w.world.c (redCoeffs l j C (mulX d.P i k))

theorem headRow (c : I) (m : ℕ) (b z : Rect d.P d.Q) (hz : b.2.val ≤ z.2.val) :
    coeffRow t d w c m (short t c) b z =
      if b = z then atOrder w m (t.A c) else 0 := by
  have hn : z.2.val+1 ≠ b.2.val := by omega
  funext n
  unfold coeffRow
  rw [II161.one C j t c d.P d.Q _ rfl,nilShift C (d:=d)]
  by_cases h : b = z <;> simp [h,hn,atOrder,partZero]

theorem tailRow (c : I) (m : ℕ) (b z : Rect d.P d.Q) (n : ℕ) :
    coeffRow t d w c m (far t c) b z n =
      if b.2 = z.2 then U d w b.1 z.1 * atOrder w m (t.B c) n else 0 := by
  unfold coeffRow
  rw [II161.long C j t c d.P d.Q _ rfl]
  by_cases h : b.2 = z.2 <;> simp [h,partZero,partSmul,Polynomial.eval₂_mul,U,atOrder]
end II166
