import Core.Expansion230
import Core.Deep222
import Core.Order226
noncomputable section
namespace II230
open II105 II106 II107 II195 II222 II228 II229 Finset Filter
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K]
    {q m M : ℕ} (a : Alphabet K q m M)
def label (q n : ℕ) : Lab q := if hn : 0<n ∧ n.Coprime q then ⟨n,hn⟩ else ⟨1,one_pos,Nat.coprime_one_left _⟩
theorem ok (h n : ℕ) (hn : n ∈ (merged a h).support) : (label q n).val = n := by
  obtain ⟨p,c,_⟩ := valid a h n hn
  unfold label
  rw [dif_pos (And.intro p c)]
def R (x t : K) (h j : ℕ) : AffineRow K (Obs q) :=
  (t,0) + ∑ n ∈ (merged a h).support, ∑ i ∈ range (j+1),
    II222.coeff (merged a h n) x (q^h*n) j i • coordinate (label q n,i)
def T (f : PowerSeries K) (x : K) (q h : ℕ) (z : Obs q) :=
  jets f (x^(q^h*z.1.val)) z.2
def off (P : Polynomial K × Polynomial K) (x : K) (h j : ℕ) :=
  ∑ r ∈ range h, ∑ n ∈ (merged a r).support, ∑ i ∈ range (j+1),
    II222.coeff (merged a r n) x (q^r*n) j i * source P (x^(q^r*n)) i
set_option maxHeartbeats 1000000 in
theorem evaluate (P : Polynomial K × Polynomial K) (f b : PowerSeries K)
    (eq : f = b + ∑ d ∈ a.S, (a.A d).toPowerSeries * sub (q*d) f)
    (rat : b * P.2.toPowerSeries = P.1.toPowerSeries)
    (reg : ∀ z : K, ‖algebraMap K ℂ z‖ < 1 → P.2.eval z ≠ 0)
    (x : K) (hx : disk x) (h j : ℕ) (ai : AlgebraicIndependent K (T f x q h)) :
    jets f x j = rowValue (R a x (off a P x h j) h j) (T f x q h) := by
  unfold jets
  conv_lhs => rw [expansion a f b eq h]
  rw [thetaAdd,R,sum_add_row,sum_rows]
  apply (show ∀ {w : ℂ} {F : PowerSeries K} {v}, atVal w F v → ev w F = v from fun h => h.2)
  apply atVal.add
  · simp only [offset,off,rowValue,Finsupp.sum_zero_index,add_zero,map_sum,map_mul,thetaSum,total]
    apply atVal.sum
    intro r _
    apply atVal.sum
    intro n hn
    have p := Nat.mul_pos (pow_pos a.pq r) (valid a r n hn).1
    rw [sub,dif_pos p.ne']
    apply valProduct
    intro i
    rw [← map_pow]
    exact input P b rat reg _ (power hx _ p) _
  rw [total,thetaSum]
  apply atVal.sum
  intro n hn
  have p := Nat.mul_pos (pow_pos a.pq h) (valid a h n hn).1
  rw [sum_rows,sub,dif_pos p.ne']
  simp only [scalar_row,coordinateValue]
  apply valProduct
  intro i
  rw [← map_pow]
  have cv : Summable (fun k => algebraMap K ℂ (PowerSeries.coeff k (theta^[i] f)) *
      (algebraMap K ℂ (x^(q^h*(label q n).val)))^k) := by
    by_contra ht
    exact ai.ne_zero (label q n,i) (tsum_eq_zero_of_not_summable ht)
  simp only [T,ok a h n hn] at cv ⊢
  exact ⟨cv.norm,rfl⟩
end II230
