import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaPolyHouse
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped NumberField Classical
variable {K α ι κ : Type} [Field K] [NumberField K] [Fintype κ]
    {τ : ι → K} {J : ι → κ → K} {L T h : ℝ}
    (ht : DenHouse τ T) (hj : DenHouse (fun x : ι × κ => J x.1 x.2) L)

theorem scaledProduct (s : Finset α) (w : α → ι) {a : K} (ha : IntegralHouse a h) :
    PolyHouse ((∏ i ∈ s, C ((ht.q * hj.q : ℕ):K)*affineVars τ J (w i))*C a)
      (h+s.card*(T+L+log (Fintype.card κ+1))) := by
  induction s using Finset.induction_on with
  | empty => simpa using (PolyHouse.const (κ:=κ) ha)
  | @insert i s hi ih =>
    let q := ht.q * hj.q
    have e : C (q:K)*affineVars τ J (w i) =
        C ((q:K)*τ (w i)) + linearForm (fun j => (q:K)*J (w i) j) := by
      simp [affineVars,linearForm,mul_add,mul_sum,map_mul,mul_assoc]
    have b : IntegralHouse ((q:K)*τ (w i)) (T+L) := by
      simpa [q,mul_comm,mul_left_comm,mul_assoc] using
        (ht.scaled (w i)).mul (IntegralHouse.nat (K:=K) hj.q hj.bound)
    have c : ∀ j, IntegralHouse ((q:K)*J (w i) j) (T+L) := by
      intro j
      simpa [q,mul_assoc] using
        (IntegralHouse.nat (K:=K) ht.q ht.bound).mul (hj.scaled (w i,j))
    rw [prod_insert hi,mul_assoc,e,card_insert_of_notMem hi]
    convert affineMul _ _ _ b c ih using 1
    push_cast
    ring

theorem scaledTerm (u : ℕ) (t : ι →₀ ℕ) (hu : t.sum (fun _ n => n) ≤ u)
    {a : K} (ha : IntegralHouse a h) :
    PolyHouse (C (((ht.q*hj.q:ℕ):K)^u)*aeval (affineVars τ J) (monomial t a))
      (h+u*(T+L+log (Fintype.card κ+1))) := by
  let j := t.sum (fun _ n => n)
  have he : u-j+j = u := Nat.sub_add_cancel hu
  obtain ⟨w,hw⟩ := word (k:=K) t (j:=j) rfl
  let q := ht.q*hj.q
  have b : (q:ℝ) ≤ exp (T+L) := by
    rw [Real.exp_add]
    simpa [q] using mul_le_mul ht.bound hj.bound (by positivity) (exp_pos _).le
  have c : IntegralHouse ((q:K)^(u-j)) ((u-j:ℕ)*(T+L):ℝ) := by
    have d : ((q^(u-j):ℕ):ℝ) ≤ exp (((u-j:ℕ):ℝ)*(T+L)) := by
      rw [Real.exp_nat_mul,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) b _
    simpa using IntegralHouse.nat (K:=K) _ d
  have e : C ((q:K)^u)*aeval (affineVars τ J) (monomial t a) =
      (∏ i, C (q:K)*affineVars τ J (w i))*C ((q:K)^(u-j)*a) := by
    rw [hw,map_mul,map_prod,aeval_C,MvPolynomial.algebraMap_eq]
    simp only [aeval_X,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,map_mul,map_pow]
    conv_lhs => lhs; arg 2; rw [← he]
    rw [pow_add]
    ring
  rw [e]
  intro z
  apply (scaledProduct ht hj univ w (c.mul ha) z).mono
  rw [card_univ,Fintype.card_fin,Nat.cast_sub hu]
  have g : 0 ≤ log (Fintype.card κ+1) := Real.log_nonneg (by simp)
  nlinarith [mul_nonneg (show (0:ℝ) ≤ u-(j:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hu)) g]
end I4Dispersa
