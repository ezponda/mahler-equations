import Core.Return159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}

open II157 II119

open II154
variable {T : Tags N G} {d : Pair l j T J}

abbrev Terms (t : Data l q I G) (d : Pair l j T J) (i : I) (k : ℕ) :=
  ↥(alphabet t i) × Rect d.P d.Q × (Σ a : ↥(antidiagonal k), ↥(range (a.val.2+1)))
variable {i : I} {k : ℕ}
def factor (t : Data l q I G) (d : Pair l j T J) (i : I) (k : ℕ)
    (a : Rect d.P d.Q) (z : Terms t d i k) :=
  part z.2.2.1.val.1 (poly j d.P d.Q t i z.1 a z.2.1) *
    Polynomial.C (bin (q*z.1.val) z.2.2.1.val.2 z.2.2.2.val : base l j)
theorem earlier (z : Terms t d i k) : z.2.2.2.val ≤ k := by
  have h := mem_antidiagonal.mp z.2.2.1.property
  have p := mem_range.mp z.2.2.2.property
  omega

def raw (a : Model t d) (b : Σ i, G i) (z : Rect d.P d.Q) :=
  a.par.raw b z.1.val z.2.val

def feed (hq : 2 ≤ q) (a : Model t d) (b : Σ i, G i) (m : ℕ) (hm : 0 < m)
    (z : Terms t d b.1 k) :=
  expand ((if z.1.val = 1 ∨ z.1.val = l then 1 else z.1.val) * m)
    (by split; simpa using hm.ne'; exact Nat.mul_ne_zero (by intro h; have := letter t b.1 hq _ z.1.property; rw [h,mul_zero] at this; omega) hm.ne')
    (diff z.2.2.2.val (raw a b z.2.1))

theorem flat (hq : 2 ≤ q) (a : Model t d) (co : Coherent hq a)
    (b : Σ i, G i) (z : Rect d.P d.Q) (k : ℕ) :
    diff k (raw a b z) = diff k (src j d.P d.Q t b.1 b.2 z) +
      ∑ e : Terms t d b.1 k, (scale l e.1.val : PowerSeries (base l j)) *
        (factor t d b.1 k z e : PowerSeries (base l j)) *
        expand (q*e.1.val) (by have := letter t b.1 hq _ e.1.property; omega)
          (diff e.2.2.2.val (raw a b e.2.1)) := by
  rw [jetEq j d.P d.Q t b.1 b.2 hq (raw a b) (co b) z k]
  simp only [Terms,Fintype.sum_prod_type,Fintype.sum_sigma,factor]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro w' _
  rw [← sum_attach]
  apply sum_congr rfl
  intro v _
  rw [← sum_attach]
  rfl
