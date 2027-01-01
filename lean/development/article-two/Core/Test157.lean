import Core.Column157
noncomputable section
namespace II157
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}

variable (P Q : Polynomial R) (t : Data l q I G) (i : I)
def test (x : K × K) (r s : ℕ) (b : Rect P Q) :=
  C (mon x.1 b.1.val r * mon x.2 b.2.val s)
omit [CharZero K] in
theorem testX (p : P.Monic) (p0 : 0 < P.natDegree) (x : K × K)
    (hx : (Polynomial.X-Polynomial.C x.1)^(J+1) ∣ P.map R.subtype)
    (r s : ℕ) (hr : r ≤ J) (b : Rect P Q) (B : PowerSeries K) :
    (∑ a : Rect P Q, test P Q x r s a *
      (if a.2 = b.2 then C (mulX P a.1 b.1 : K) * B else 0)) =
    C x.1 * B * test P Q x r s b +
      if 0 < r then B * test P Q x (r-1) s b else 0 := by
  simp only [Fintype.sum_prod_type,test,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  have e := congrArg (C : K →+* PowerSeries K) (transfer P p p0 J x.1 hx r hr b.1)
  simp only [map_sum,map_mul] at e
  simp only [map_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [show ∀ a c d : PowerSeries K, a*c*(d*B) = a*d*(c*B) by intros; ring]
  rw [← sum_mul,e]
  split <;> simp <;> ring

omit [CharZero K] in
theorem testW (p : Q.Monic) (p0 : 0 < Q.natDegree) (x : K × K)
    (hx : (Polynomial.X-Polynomial.C x.2)^(J+1) ∣ Q.map R.subtype)
    (r s : ℕ) (hs : s ≤ J) (b : Rect P Q) (B : PowerSeries K) :
    (∑ a : Rect P Q, test P Q x r s a *
      (if a.1 = b.1 then C (mulX Q a.2 b.2 : K) * B else 0)) =
    C x.2 * B * test P Q x r s b +
      if 0 < s then B * test P Q x r (s-1) b else 0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [test,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  have e := congrArg (C : K →+* PowerSeries K) (transfer Q p p0 J x.2 hx s hs b.2)
  simp only [map_sum,map_mul] at e
  simp only [map_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [show ∀ a c d : PowerSeries K, a*c*(d*B) = c*d*(a*B) by intros; ring]
  rw [← sum_mul,e]
  split <;> simp <;> ring

variable (p : P.Monic) (p0 : 0 < P.natDegree) (q' : Q.Monic) (q0 : 0 < Q.natDegree)
    (x : K × K)
    (hx : (Polynomial.X-Polynomial.C x.1)^(J+1) ∣ P.map R.subtype)
    (hy : (Polynomial.X-Polynomial.C x.2)^(J+1) ∣ Q.map R.subtype)
include p p0 q' q0 hx hy in
theorem testBranch (r s : ℕ) (hr : r ≤ J) (hs : s ≤ J) (b : Rect P Q) (d : ℕ) :
    (∑ a, test P Q x r s a * baseEntry P Q t i d a b) =
    (II106.weight t i x d).toPowerSeries * test P Q x r s b +
    (if d = l ∧ 0 < r then (liftP K (t.B i)).toPowerSeries * test P Q x (r-1) s b else 0) +
    (if d = 1 ∧ 0 < s then (liftP K (t.D i)).toPowerSeries * test P Q x r (s-1) b else 0) := by
  by_cases h : d = 1
  · subst d
    simp only [baseEntry,entry,ite_true,mul_add,sum_add_distrib,Subring.subtype_apply]
    rw [testW P Q q' q0 x hy r s hs b]
    simp [II106.weight,hp.out.ne_one.symm,mul_ite,mul_add,mul_comm,add_assoc]
  by_cases k : d = l
  · subst d
    simp only [baseEntry,entry,ite_eq_right h,ite_true,Subring.subtype_apply]
    rw [testX P Q p p0 x hx r s hr b]
    simp [II106.weight,h]
  simp [II106.weight,baseEntry,entry,h,k,mul_ite,mul_comm]
  left; left; exact (map_natCast Polynomial.coeToPowerSeries.ringHom l).symm


include p0 q0 in
omit [CharZero K] in
theorem testSeed (r s : ℕ) (u : PowerSeries K) :
    (∑ a, test P Q x r s a * (if seedAt P Q a then u else 0)) =
    if r = 0 ∧ s = 0 then u else 0 := by
  let z : Rect P Q := (⟨0,p0⟩,⟨0,q0⟩)
  rw [sum_eq_single z]
  · by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
      simp [test,seedAt,z,mon,Polynomial.coeff_one,hr,hs]
  · intro a _ h
    have ne : ¬seedAt P Q a := fun e => h (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    simp [ne]
  · simp
