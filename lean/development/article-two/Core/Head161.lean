import Core.Main159
noncomputable section
namespace II161
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]

theorem rat (x : base l j) (y : ℚ) (e : x.val = algebraMap ℚ K y)
    (h : Nat.Coprime y.den l) : redCoeffs l j C x = y.num / (y.den : C) := by
  have E : x * (y.den : base l j) = y.num := by
    apply Subtype.ext
    simp only [Subring.coe_mul,Subring.coe_natCast,Subring.coe_intCast,e]
    change (y:K) * y.den = y.num
    rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr y.den_ne_zero)]
  have ne : (y.den : C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp h.symm
  apply (eq_div_iff ne).mpr
  simpa only [map_mul,map_natCast,map_intCast] using congrArg (redCoeffs l j C) E

theorem redCoeff (p : Polynomial ℚ) (n : ℕ) :
    (red C p).coeff n = (p.coeff n).num / ((p.coeff n).den : C) := by
  unfold red
  rw [Polynomial.finsetSum_coeff,sum_eq_single n]
  · simp
  · intro b _ h
    simp [Polynomial.coeff_monomial,h]
  · intro h
    simp [Polynomial.notMem_support_iff.mp h]

variable (j : K →+* L)
def lift (p : Polynomial ℚ) (h : good l p) := Classical.choose (integralPoly j h)
theorem maps (p : Polynomial ℚ) (h : good l p) :
    (lift j p h).map (redCoeffs l j C) = red C p := by
  ext n
  rw [Polynomial.coeff_map,redCoeff]
  apply rat _ _ _ _ (h n)
  have e : PowerSeries.map (base l j).subtype (lift j p h : PowerSeries (base l j)) =
      (liftP K p).toPowerSeries := Classical.choose_spec (integralPoly j h)
  simpa only [coeff_map,Polynomial.coeff_coe,Subring.subtype_apply,liftP,Polynomial.coeff_map]
    using congrArg (coeff n) e


variable (t : Data l q I G) (i : I) (P Q : Polynomial (base l j))
theorem lift_spec (p : Polynomial ℚ) (h : good l p) :
    PowerSeries.map (base l j).subtype (lift j p h : PowerSeries (base l j)) =
      (liftP K p).toPowerSeries := Classical.choose_spec (integralPoly j h)

theorem one (e : ↥(alphabet t i)) (he : e.val = 1) (a b : Rect P Q) :
    (poly j P Q t i e a b).map (redCoeffs l j C) =
      (if a=b then red C (t.A i) else 0) +
      (if a.1=b.1 then Polynomial.C (redCoeffs l j C (mulX Q a.2 b.2)) * red C (t.D i) else 0) := by
  have E := Classical.choose_spec (polyEntry j P Q t i e a b)
  change (scale l e.val : PowerSeries K) * PowerSeries.map (base l j).subtype
    (poly j P Q t i e a b : PowerSeries (base l j)) = _ at E
  let U := (if a=b then lift j (t.A i) (t.ok i).1 else 0) +
      (if a.1=b.1 then Polynomial.C (mulX Q a.2 b.2) * lift j (t.D i) (t.ok i).2.2.1 else 0)
  have H : poly j P Q t i e a b = U := by
    apply Polynomial.coe_injective (base l j)
    apply PowerSeries.map_injective (base l j).subtype (fun _ _ h => Subtype.ext h)
    by_cases h : a=b <;> by_cases k : a.1=b.1 <;>
      simpa [U,baseEntry,II157.entry,scale,he,h,k,lift_spec] using E
  rw [H]
  by_cases h : a=b <;> by_cases k : a.1=b.1 <;> simp [U,h,k,maps]

theorem long (e : ↥(alphabet t i)) (he : e.val = l) (a b : Rect P Q) :
    (poly j P Q t i e a b).map (redCoeffs l j C) =
      if a.2=b.2 then Polynomial.C (redCoeffs l j C (mulX P a.1 b.1)) * red C (t.B i) else 0 := by
  have E := Classical.choose_spec (polyEntry j P Q t i e a b)
  change (scale l e.val : PowerSeries K) * PowerSeries.map (base l j).subtype
    (poly j P Q t i e a b : PowerSeries (base l j)) = _ at E
  let U := if a.2=b.2 then Polynomial.C (mulX P a.1 b.1) * lift j (t.B i) (t.ok i).2.1 else 0
  have H : poly j P Q t i e a b = U := by
    apply Polynomial.coe_injective (base l j)
    apply PowerSeries.map_injective (base l j).subtype (fun _ _ h => Subtype.ext h)
    by_cases h : a.2=b.2 <;> simpa [U,baseEntry,II157.entry,scale,he,h,hp.out.ne_one,lift_spec] using E
  rw [H]
  by_cases h : a.2=b.2 <;> simp [U,h,maps]
