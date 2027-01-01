import Core.Stable229
noncomputable section
namespace II230
open II228 II229 PowerSeries Finset
open scoped Classical
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)
def sub (d : ℕ) (f : PowerSeries K) := if h : d ≠ 0 then expand d h f else 0
def total (h : ℕ) (f : PowerSeries K) :=
  ∑ n ∈ (merged a h).support, (merged a h n).toPowerSeries * sub (q^h*n) f
def offset (b : PowerSeries K) (h : ℕ) := ∑ i ∈ range h, total a i b

theorem poly (d : ℕ) (hd : d ≠ 0) (P : Polynomial K) :
    expand d hd P.toPowerSeries = (P.comp (Polynomial.X^d)).toPowerSeries := by
  induction P using Polynomial.induction_on' with
  | add p r p1 r1 => simp [Polynomial.add_comp,p1,r1]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.pow_comp,
      Polynomial.C_comp,Polynomial.X_comp]
    simp [expand_C]

theorem regroup (h : ℕ) (f : PowerSeries K) :
    total a (h+1) f = ∑ b ∈ (merged a h).support ×ˢ a.S,
      (product a h (merged a h) b).toPowerSeries * sub (q^(h+1)*(b.1*b.2)) f := by
  let L : (ℕ →₀ Polynomial K) →+ PowerSeries K :=
    Finsupp.liftAddHom (fun n => {
      toFun := fun P : Polynomial K => P.toPowerSeries * sub (q^(h+1)*n) f
      map_zero' := by simp
      map_add' := by intros;simp [add_mul] })
  change L (merged a (h+1)) = _
  rw [merged,map_sum]
  apply sum_congr rfl
  intro b _
  simp [L]

theorem expansion (f b : PowerSeries K)
    (eq : f = b + ∑ d ∈ a.S, (a.A d).toPowerSeries * sub (q*d) f)
    (h : ℕ) : f = offset a b h + total a h f := by
  induction h with
  | zero => simp [offset,total,merged,sub]
  | succ h ih =>
    rw [offset,sum_range_succ,add_assoc,regroup,Finset.sum_product]
    refine ih.trans (congrArg (_ + ·) ?_)
    unfold total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have pn := Nat.mul_pos (pow_pos a.pq h) (II229.valid a h n hn).1
    conv_lhs => rw [eq,sub,dif_pos pn.ne',map_add,map_sum,mul_add,mul_sum]
    conv_rhs => lhs; rw [sub,dif_pos pn.ne']
    congr 1
    apply sum_congr rfl
    intro d hd
    have pd := Nat.mul_pos a.pq (a.pm.trans_le (a.bounds d hd).1)
    have E : q^(h+1)*(n*d) = q^h*n*(q*d) := by rw [pow_succ];ring
    rw [sub,dif_pos pd.ne',map_mul,poly,← expand_mul,product,Polynomial.coe_mul,← mul_assoc]
    dsimp only
    rw [E,sub,dif_pos (Nat.mul_pos pn pd).ne']
end II230
