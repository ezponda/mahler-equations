import Core.Law159
import Core.Input159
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
variable (j : K →+* L) (P Q : Polynomial (base l j)) (t : Data l q I G)
    (i : I) (g : G i)

def poly (d : ↥(alphabet t i)) (a b : Rect P Q) :=
  Classical.choose (polyEntry j P Q t i d a b)
def src (a : Rect P Q) :=
  if seedAt P Q a then liftSeries _ (input t K i g) (integralInput j t i g)
  else 0
theorem srcClear (a : Rect P Q) (k : ℕ) :
    ∃ d p : Polynomial (base l j), d.coeff 0 = 1 ∧
      (d : PowerSeries (base l j)) * diff k (src j P Q t i g a) = (p : PowerSeries (base l j)) := by
  unfold src
  split
  · exact inputLiftClear j t i g k
  · have z : diff k (0 : PowerSeries (base l j)) = 0 := by ext; simp [coeff_diff]
    exact ⟨1,0,by simp,by simp [z]⟩

theorem integralEq (hq : 2 ≤ q) (Y : Rect P Q → PowerSeries (base l j))
    (h : col j P Q t i g hq Y) (a : Rect P Q) :
    Y a = src j P Q t i g a + ∑ d : ↥(alphabet t i), ∑ b,
      (scale l d.val : PowerSeries (base l j)) *
      (poly j P Q t i d a b : PowerSeries (base l j)) *
      expand (q*d.val) (by have := letter t i hq _ d.property; omega) (Y b) := by
  have inj : Function.Injective (PowerSeries.map (base l j).subtype) := by
    intro f g e
    ext n
    simpa only [coeff_map,Subring.subtype_apply] using congrArg (coeff n) e
  apply inj
  have E := h.2 a
  simp only [Function.comp_apply] at E
  rw [E,map_add]
  congr 1
  · unfold src
    split <;> simp [liftMap]
  rw [map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul,map_mul,map_natCast,PowerSeries.map_expand]
  rw [show (scale l d.val : PowerSeries K) *
    PowerSeries.map (base l j).subtype (poly j P Q t i d a b : PowerSeries (base l j)) = _
      from Classical.choose_spec (polyEntry j P Q t i d a b)]

theorem jetEq (hq : 2 ≤ q) (Y : Rect P Q → PowerSeries (base l j))
    (h : col j P Q t i g hq Y) (a : Rect P Q) (k : ℕ) :
    diff k (Y a) = diff k (src j P Q t i g a) +
    ∑ d : ↥(alphabet t i), ∑ b, ∑ e ∈ antidiagonal k, ∑ v ∈ range (e.2+1),
      (scale l d.val : PowerSeries (base l j)) *
      ((part e.1 (poly j P Q t i d a b) * Polynomial.C (bin (q*d.val) e.2 v : base l j) :
        Polynomial (base l j)) : PowerSeries (base l j)) *
      expand (q*d.val) (by have := letter t i hq _ d.property; omega) (diff v (Y b)) := by
  conv_lhs => rw [integralEq j P Q t i g hq Y h a]
  simp only [diff_add,diff_sum,expanded]
