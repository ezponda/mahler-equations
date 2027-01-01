import ArticleOne.I4ContactoAngleCount
open Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles
noncomputable section

def bands (W t : ℝ) := range ⌊W/t⌋₊
def levels (Y W D a b : ℝ) :=
  (range (⌊(Y+D+a+W+b)/b⌋₊+1)).filter fun m : ℕ => Y ≤ m*b

theorem grid {a Y W D b t x y : ℝ} (pa : 0 ≤ a) (py : 0 ≤ Y) (pb : 0 < b)
    (bt : b ≤ t) (hx : x ∈ Set.Icc a (a+W-t)) (hy : y ∈ Set.Icc (Y+2*t) (Y+D-2*t)) :
    ∃ i ∈ bands W t, ∃ m ∈ levels Y W D a b, (x,y) ∈ cell (a+i*t) t (m*b) b := by
  have pt := pb.trans_le bt
  obtain ⟨lx,ux⟩ := hx
  obtain ⟨ly,uy⟩ := hy
  let i := ⌊(x-a)/t⌋₊
  let m := ⌊(x+y)/b+1/2⌋₊
  have il : (i:ℝ)*t ≤ x-a := (le_div_iff₀ pt).mp (Nat.floor_le (div_nonneg (by linarith) pt.le))
  have ih : x-a < ((i:ℝ)+1)*t := (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one _)
  have ml : (m:ℝ) ≤ (x+y)/b+1/2 := Nat.floor_le (add_nonneg (div_nonneg (by linarith) pb.le) (by norm_num))
  have mh : (x+y)/b+1/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have low := (le_div_iff₀ pb).mp (show (m:ℝ)-1/2 ≤ (x+y)/b by linarith)
  have high := (div_lt_iff₀ pb).mp (show (x+y)/b < m+1/2 by linarith)
  refine ⟨i,mem_range.mpr ?_,m,mem_filter.mpr ⟨mem_range.mpr ?_,by linarith⟩,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ pt,Nat.cast_succ]; linarith
  · apply Nat.lt_succ_of_le
    exact Nat.le_floor ((le_div_iff₀ pb).mpr (by linarith))
  exact ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,⟨by dsimp;linarith,by dsimp;linarith⟩⟩
