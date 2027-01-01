import Exact.DilationBox

/-! A finite truncation in the first prime and the exact resonant remainder
in the original power series. -/
noncomputable section
namespace ArticleI.PrimitiveBands
open scoped Classical
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]
variable {s : Axis T} {f : I → Series} (r : PrimitiveBands s L f)

theorem boxPos (n J : ℕ) : 0 < r.box n J :=
  Nat.mul_pos r.factorPos (Nat.mul_pos (pow_pos (by have := r.px;omega) _)
    (pow_pos (by have := r.qy;omega) _))

def cutSet (n : ℕ) := ((Set.finite_Iic (r.box n 0)).preimage (indexInj r.ht).injOn).toFinset.filter
  (fun a => a s.x < s.v*n)

def cut (n : ℕ) (j : L) :=
  (MvPowerSeries.truncFinset K (r.cutSet n)).comp (r.frac j)

def front (n : ℕ) (c : I → K) := expression T L (fun j => r.cut n j c)

theorem cutCoeff (n : ℕ) (c : I → K) (j : L) (a : T →₀ ℕ) :
    (r.cut n j c).coeff a = if a s.x < s.v*n then MvPowerSeries.coeff a (r.frac j c) else 0 := by
  rw [cut,LinearMap.comp_apply]
  by_cases h : a ∈ r.cutSet n
  · rw [MvPowerSeries.coeff_truncFinset_of_mem _ h,if_pos (Finset.mem_filter.mp h).2]
  rw [MvPowerSeries.coeff_truncFinset_eq_zero _ h]
  split
  next ax =>
    by_contra v
    have d := r.boxFull j c (Ne.symm v) ax
    have le := Nat.le_of_dvd (r.boxPos n 0) ((dvd_mul_right _ _).trans d)
    apply h
    exact Finset.mem_filter.mpr ⟨by simpa only [Set.Finite.mem_toFinset,Set.mem_preimage,
      Set.mem_Iic] using le,ax⟩
  rfl

theorem profileSum (c : I → K) {y : ℕ} (hy : PrimitiveIndex T y) :
    profile T y (Fintype.linearCombination K f c) =
      ∑ j : L, r.frac j c * profile T y (basisSeed j.val) := by
  obtain ⟨l,e⟩ := opLinear r.ht r.D
  have act : applyOp T r.D (Fintype.linearCombination K f c) =
      expression T L (fun j => r.num j c) := by
    simp only [← e,Fintype.linearCombination_apply,map_sum,map_smul]
    simpa only [e,r.eq,num,Fintype.linearCombination_apply] using combinedExpression r.ht r.A c
  have a := congrArg (profile T y) act
  simp only [rowAction r.ht hy,expression,map_sum] at a
  have nd : (r.D : RowRing T) ≠ 0 := left_ne_zero_of_mul (r.inv.symm ▸ one_ne_zero :
    (r.D : RowRing T)*r.U ≠ 0)
  apply mul_left_cancel₀ nd
  rw [a,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,r.formalEq]

theorem remainder (n : ℕ) (c : I → K) : ∃ v, Fintype.linearCombination K f c =
    r.front n c + V (s.x.val^(s.v*n)) v := by
  let d := s.x.val^(s.v*n)
  let g := Fintype.linearCombination K f c - r.front n c
  refine ⟨down d g,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  change g = V d (down d g)
  apply PowerSeries.ext
  intro i
  rw [V,PowerSeries.coeff_mk,downCoeff]
  split
  next h => rw [Nat.mul_div_cancel' h]
  next h =>
    obtain ⟨a,y,hy,eq⟩ := factorIndex r.ht (show 0 < i by
      by_contra! e
      exact h (by rw [Nat.eq_zero_of_le_zero e];simp))
    have lt : a s.x < s.v*n := by
      by_contra! t
      apply h
      rw [eq,s.factors]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow _ t) _) _) _
    rw [eq,← profileCoeff]
    unfold g
    rw [map_sub,r.profileSum c hy,front,expression,map_sum]
    simp only [rowAction r.ht hy,← Finset.sum_sub_distrib,← sub_mul,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨b,k⟩ hk
    have t : b s.x < s.v*n := by
      rw [← show b+k=a from Finset.mem_antidiagonal.mp hk,Finsupp.add_apply] at lt
      omega
    dsimp only
    rw [map_sub,MvPolynomial.coeff_coe,r.cutCoeff,if_pos t,sub_self,zero_mul]

theorem combinedFront {J : Type} [Fintype J] (n : ℕ) (v : J → I → K) (w : J → K) :
    ∑ i, w i • r.front n (v i) = r.front n (∑ i, w i • v i) := by
  unfold front
  rw [combinedExpression r.ht]
  simp only [map_sum,map_smul]

theorem largeFront (H n : ℕ) (c : I → K) {a : T →₀ ℕ} (j : L)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0)
    (lt : a s.x < s.v*n) (big : H < index T a) :
    largeLabel (s.x.val^(s.v*n)) H (r.front n c) := by
  apply labelOfExpression r.ht _ j a _ big
  · rw [(r.ht _ s.x.property).pow_dvd_iff_le_factorization (indexPos r.ht a).ne',
      indexFactor r.ht]
    exact lt.not_ge
  rw [r.cutCoeff,if_pos lt]
  exact nz
end ArticleI.PrimitiveBands
