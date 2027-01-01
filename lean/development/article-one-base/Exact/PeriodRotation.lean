import Exact.PeriodInverse

/-! Primitive rotation, exact removal of the resonant coefficients and
the polynomial loss when multiplying by a repeated period factor. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {p d t k h : ℕ} {u : Series} {g : Rot p}

theorem finiteShort (a : ∀ i > h, coeff i u = 0) : shortZ h u := by
  refine ⟨trunc (h+1) u,Nat.le_of_lt_succ (natDegree_trunc_lt u h),?_⟩
  apply PowerSeries.ext
  intro i
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · exact (a i (by omega)).symm

theorem primitiveLevel (hp : p.Prime) (n : ℕ) :
    ∃ g : Rot p, IsPrimitiveRoot (rootVal p g) (p^n) := by
  let : NeZero (p^n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨w,hw⟩ := (enoughK (p^n)).prim
  exact ⟨⟨Units.mk0 w (hw.ne_zero (NeZero.ne _)),n,Units.ext
    (by rw [Units.val_pow_eq_pow_val];exact hw.pow_eq_one)⟩,hw⟩

theorem periodShort (le : t*(k+1) ≤ h) : shortZ h (periodFactor t k) := by
  refine ⟨(1-Polynomial.X^t)^(k+1),?_,by simp [periodFactor]⟩
  rw [Polynomial.natDegree_pow,mul_comm]
  apply le_trans _ le
  exact Nat.mul_le_mul_right _ (Polynomial.natDegree_sub_le _ _ |>.trans (by simp))

theorem periodLattice (dv : d ∣ t) (hd : 0 < d) {i : ℕ}
    (a : coeff i (periodFactor t k) ≠ 0) : d ∣ i := by
  obtain ⟨l,rfl⟩ := dv
  have e : periodFactor (d*l) k = V d (periodFactor l k) := by
    rw [Vexpand hd.ne']
    simp [periodFactor,pow_mul]
  by_contra v
  simp [e,V,v] at a

theorem periodInvariant (prim : IsPrimitiveRoot (rootVal p g) d) (dv : d ∣ t) (k : ℕ) :
    rotate g (periodFactor t k) = periodFactor t k := by
  have eq := (prim.pow_eq_one_iff_dvd t).mpr dv
  change rescale _ _ = _
  rw [periodFactor,map_pow,map_sub,map_one,map_pow,rescale_X,mul_pow,← map_pow,eq,map_one,one_mul]

theorem periodCoeff (prim : IsPrimitiveRoot (rootVal p g) d) (dv : d ∣ t) (k i : ℕ)
    (u : Series) : coeff i (periodFactor t k * increment u g) =
      (rootVal p g ^ i - 1) * coeff i (periodFactor t k * u) := by
  have eq : periodFactor t k * rotate g u = rotate g (periodFactor t k * u) := by
    change _ = rescale _ _
    rw [map_mul]
    exact congrArg (· * rotate g u) (periodInvariant prim dv k).symm
  rw [increment,mul_sub,eq,map_sub,sub_mul,one_mul]
  change coeff i (rescale _ _) - _ = _
  rw [coeff_rescale]

def omitMultiples (d : ℕ) (u : Series) := u - V d (down d u)

theorem omitCoeff (d i : ℕ) (u : Series) :
    coeff i (omitMultiples d u) = if d ∣ i then 0 else coeff i u := by
  rw [omitMultiples,map_sub,V,coeff_mk,downCoeff]
  split
  next v => rw [Nat.mul_div_cancel' v,sub_self]
  rw [sub_zero]

theorem periodOmit (hd : 0 < d) (dv : d ∣ t) (k i : ℕ) (u : Series) :
    coeff i (periodFactor t k * omitMultiples d u) =
      if d ∣ i then 0 else coeff i (periodFactor t k * u) := by
  rw [coeff_mul,coeff_mul]
  split
  next yes =>
    apply sum_eq_zero
    rintro ⟨a,b⟩ mem
    have e : a+b = i := mem_antidiagonal.mp mem
    change coeff a _ * coeff b _ = 0
    by_cases v : coeff a (periodFactor t k) = 0
    · rw [v,zero_mul]
    have z := (Nat.dvd_add_right (periodLattice dv hd v)).mp (e.symm ▸ yes : d ∣ a+b)
    rw [omitCoeff,if_pos z,mul_zero]
  next no =>
    apply sum_congr rfl
    rintro ⟨a,b⟩ mem
    have e : a+b = i := mem_antidiagonal.mp mem
    change coeff a _ * coeff b _ = coeff a _ * coeff b _
    by_cases v : coeff a (periodFactor t k) = 0
    · rw [v,zero_mul,zero_mul]
    rw [omitCoeff,if_neg (fun z => no (e ▸ dvd_add (periodLattice dv hd v) z))]

theorem periodRecover (hd : 0 < d) (prim : IsPrimitiveRoot (rootVal p g) d)
    (dv : d ∣ t) (ht : 0 < t) (le : t ≤ h)
    (v : ∀ i > h, coeff i (periodFactor t k * increment u g) = 0) :
    omitMultiples d u ∈ seedBound h := by
  apply restoreSeeds (k:=k) ht le (by rw [omitCoeff,if_pos (dvd_zero _)])
  apply finiteShort
  intro i hi
  rw [periodOmit hd dv]
  split
  · rfl
  next no =>
    have e := v i hi
    rw [periodCoeff prim dv] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (mt (prim.pow_eq_one_iff_dvd i).mp no))
end ArticleI
