import Core.Diff159
noncomputable section
namespace II159
open II106 II107 II154.Raw II157 PowerSeries
variable {R : Type} [CommRing R]
private theorem polySum {ι : Type} (s : Finset ι) (f : ι → PowerSeries R)
    (h : ∀ i ∈ s, ∃ a : Polynomial R, f i = a.toPowerSeries) :
    ∃ a : Polynomial R, ∑ i ∈ s, f i = a.toPowerSeries := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu⟩ := h a (by simp)
    obtain ⟨v,hv⟩ := ih (fun i hi => h i (by simp [hi]))
    exact ⟨u+v,by rw [Finset.sum_insert ha,hu,hv,Polynomial.coe_add]⟩

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type}
private theorem inputLift (j : K →+* L) (t : Data l q I G) (i : I) (g : G i) :
    ∃ d a : Polynomial (II119.base l j), d.coeff 0 = 1 ∧
      d.toPowerSeries * liftSeries _ (input t K i g) (integralInput j t i g) =
      a.toPowerSeries := by
  let S := II119.base l j
  let D : Polynomial S := (1-Polynomial.X^(t.a i g))^(t.b i g)
  let P := liftP K (t.p i g)
  have hc (n : ℕ) : P.coeff n ∈ S := by
    rw [← Polynomial.coeff_coe]
    exact integral j (((t.ok i).2.2.2.2 g).1) n
  let A : Polynomial S := ∑ n ∈ P.support, Polynomial.monomial n (⟨_,hc n⟩ : S)
  have he : A.map S.subtype = P := by
    simp [A,Polynomial.map_sum,Polynomial.map_monomial]
    exact Polynomial.sum_monomial_eq P
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  refine ⟨D,A,?_,?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [D,ha.ne']
  apply PowerSeries.map_injective S.subtype Subtype.val_injective
  rw [map_mul,liftMap]
  have ed : PowerSeries.map S.subtype D.toPowerSeries =
      (liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))).toPowerSeries := by
    simp [D,liftP]
  have ea : PowerSeries.map S.subtype A.toPowerSeries = (A.map S.subtype).toPowerSeries := by
    ext n; simp
  rw [ed,ea,he]
  have nz : constantCoeff (liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))).toPowerSeries ≠ 0 :=
    (denom t i g).trans_ne one_ne_zero
  rw [input,← mul_assoc,PowerSeries.mul_inv_cancel _ nz,one_mul]
theorem inputClear (p d : Polynomial R) (_hd : d.coeff 0 = 1) (g : PowerSeries R)
    (eq : d.toPowerSeries * g = p.toPowerSeries) (j : ℕ) :
    ∃ a : Polynomial R, (d^(j+1)).toPowerSeries * diff j g = a.toPowerSeries := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let T := (Finset.antidiagonal j).erase (0,j)
    let F (a : ℕ × ℕ) := diff a.1 d.toPowerSeries * diff a.2 g
    have dz : diff 0 d.toPowerSeries = d.toPowerSeries := by
      ext n
      simp [coeff_diff]
    have hm : (0,j) ∈ Finset.antidiagonal j := by simp
    have h : d.toPowerSeries * diff j g = diff j p.toPowerSeries - ∑ a ∈ T, F a := by
      rw [← eq,diff_mul]
      change _ = (∑ a ∈ Finset.antidiagonal j, F a) - _
      rw [← Finset.add_sum_erase _ F hm]
      simp only [T,add_sub_cancel_right,F,dz]
    obtain ⟨B,hB⟩ := polySum T (fun a => d.toPowerSeries^j * F a) (by
      intro a ha
      obtain ⟨hne,ha'⟩ := Finset.mem_erase.mp ha
      have ea := Finset.mem_antidiagonal.mp ha'
      have lt : a.2 < j := by
        by_contra! hge
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      obtain ⟨u,hu⟩ := ih a.2 lt
      obtain ⟨v,_,hv⟩ := diff_coe a.1 d
      refine ⟨d^(j-(a.2+1)) * v * u,?_⟩
      simp only [F,hv,Polynomial.coe_mul,Polynomial.coe_pow,← hu]
      conv => lhs; lhs; rw [← Nat.sub_add_cancel (show a.2 + 1 ≤ j from lt),pow_add]
      ring)
    obtain ⟨A,_,hA⟩ := diff_coe j p
    refine ⟨d^j*A-B,?_⟩
    rw [Polynomial.coe_pow,pow_succ,mul_assoc,h,mul_sub,hA,Finset.mul_sum,hB,
      Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow]

theorem inputLiftClear (j : K →+* L) (t : Data l q I G) (i : I) (g : G i) (k : ℕ) :
    ∃ d a : Polynomial (II119.base l j), d.coeff 0 = 1 ∧
      d.toPowerSeries * diff k (liftSeries _ (input t K i g) (integralInput j t i g)) =
      a.toPowerSeries := by
  obtain ⟨d,p,hd,h⟩ := inputLift j t i g
  obtain ⟨a,ha⟩ := inputClear p d hd _ h k
  refine ⟨d^(k+1),a,?_,ha⟩
  rw [Polynomial.coeff_zero_eq_eval_zero] at hd ⊢
  simp [hd]
end II159
