import Core.Matrix169
noncomputable section
namespace II169
open II150
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {Ω : Type} [CommRing Ω] (s : Columns l j G) (k : Fin s.dim)

private theorem low_eq (x y : Fin s.dim → Ω) (h : ∀ i, lev s i < lev s k → x i = y i) :
    II121.low (lev s k) (vec s x (col s k)) = II121.low (lev s k) (vec s y (col s k)) := by
  ext n
  simp only [II121.low,WittVector.coeff_mk]
  split
  · next hn =>
    have e : n < s.len (col s k) := hn.trans (s.index k).2.isLt
    simp only [vec,WittVector.coeff_mk,dite_eq_left e]
    apply h
    rw [lev,Equiv.apply_symm_apply]
    exact hn
  · rfl

theorem plusDiff (x y z t : Fin s.dim → Ω)
    (hx : ∀ i, lev s i < lev s k → x i = y i) (hz : ∀ i, lev s i < lev s k → z i = t i) :
    plus s x z k - plus s y t k = x k-y k + (z k-t k) := by
  have E (v : Fin s.dim → Ω) : (vec s v (col s k)).coeff (lev s k) = v k := by
    rw [vec,WittVector.coeff_mk,dite_eq_left (s.index k).2.isLt]
    exact congrArg v (s.index.symm_apply_apply k)
  change (vec s x (col s k) + vec s z (col s k)).coeff (lev s k) -
    (vec s y (col s k) + vec s t (col s k)).coeff (lev s k) = _
  rw [II121.add,II121.add _ (vec s y _) (vec s t _),low_eq s k x y hx,low_eq s k z t hz,
    add_sub_add_right_eq_sub,E,E,E,E,add_sub_add_comm]

def below (x : Fin s.dim → Ω) (i : Fin s.dim) := if lev s i < lev s k then x i else 0

theorem plusTri (x z : Fin s.dim → Ω) :
    plus s x z k = x k + z k + plus s (below s k x) (below s k z) k := by
  apply sub_eq_iff_eq_add.mp
  simpa [below] using plusDiff s k x (below s k x) z (below s k z)
    (fun i hi => by simp [below,hi]) (fun i hi => by simp [below,hi])

theorem plusZero (x z : Fin s.dim → Ω)
    (hx : ∀ i, lev s i < lev s k → x i = 0) (hz : ∀ i, lev s i < lev s k → z i = 0) :
    plus s x z k = x k + z k := by
  have e : plus s (0 : Fin s.dim → Ω) 0 k = 0 := by
    have H (b) : vec s (0 : Fin s.dim → Ω) b = 0 := by ext n; simp [vec]
    simp [plus,H]
  simpa only [e,sub_zero,Pi.zero_apply] using plusDiff s k x 0 z 0 hx hz
end II169
