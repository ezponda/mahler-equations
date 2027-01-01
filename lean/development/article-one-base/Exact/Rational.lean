import Exact.Targets
noncomputable section
namespace ArticleI
open Polynomial

theorem reduced {f : Series} {N D : K[X]} (h : Represents f N D) :
    ∃ A B, Represents f A B ∧ IsCoprime A B ∧ B ∣ D := by
  have split : ∃ g A B : K[X], N = g*A ∧ D = g*B ∧ IsCoprime A B := by
    obtain ⟨A,B,hA,hB,hcop⟩ := extract_gcd N D
    exact ⟨_,A,B,hA,hB,(gcd_isUnit_iff_isRelPrime.mp hcop).isCoprime⟩
  obtain ⟨g,A,B,hA,hB,hcop⟩ := split
  have hn := h.1
  rw [hB,eval_mul] at hn
  have ng : (g : Series) ≠ 0 := by
    rw [Ne,coe_eq_zero_iff]
    intro e
    simp [e] at hn
  refine ⟨A,B,⟨right_ne_zero_of_mul hn,?_⟩,hcop,⟨g,by rw [mul_comm]; exact hB⟩⟩
  · apply mul_left_cancel₀ ng
    have H := h.2
    rw [hA,hB,coe_mul,coe_mul,mul_assoc] at H
    exact H

theorem crossIdentity {f : Series} {N D A B : K[X]}
    (h : Represents f N D) (k : Represents f A B) : N*B = A*D := by
  apply Polynomial.coe_injective K
  rw [coe_mul,coe_mul,← h.2,← k.2]
  ring

theorem reducedPoleTest {f : Series} (hz : PowerSeries.constantCoeff f = 0) :
    AllowedRHS f ↔ ∃ N D, Represents f N D ∧ IsCoprime N D ∧
      ∀ w : ℂ, D.eval₂ embed w = 0 → N.eval₂ embed w ≠ 0 →
        ∃ m : ℕ, 0 < m ∧ w ^ m = 1 := by
  constructor
  · rintro ⟨_,N,D,h,good⟩
    obtain ⟨A,B,k,c,E,e⟩ := reduced h
    refine ⟨A,B,k,c,fun w hw _ => good w ?_⟩
    rw [e,eval₂_mul,hw,zero_mul]
  · rintro ⟨N,D,h,⟨a,b,eq⟩,good⟩
    refine ⟨hz,N,D,h,fun w hw => good w hw ?_⟩
    intro hn
    have t := congrArg (eval₂ embed w) eq
    simp only [eval₂_add,eval₂_mul,hw,hn,mul_zero,add_zero,eval₂_one] at t
    exact zero_ne_one t

theorem polynomialSum (p : K[X]) (α : K) :
    HasSum (term (p : Series) (embed α)) (embed (p.eval α)) := by
  have h : ∀ n ∉ p.support, term (p : Series) (embed α) n = 0 := by
    intro n hn
    simp [term,Polynomial.coeff_coe,notMem_support_iff.mp hn]
  rw [eval_eq_sum,sum_def,map_sum]
  simpa only [term,Polynomial.coeff_coe,map_mul,map_pow] using hasSum_sum_of_ne_finset_zero h

theorem productTerms (f g : Series) (z : ℂ) :
    term (f*g) z = fun n => ∑ p ∈ Finset.antidiagonal n, term f z p.1 * term g z p.2 := by
  funext n
  unfold term
  rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_mul,← Finset.mem_antidiagonal.mp hp,pow_add]
  ring

theorem productSum {f g : Series} {z u v : ℂ} (hf : HasSum (term f z) u)
    (hg : HasSum (term g z) v) : HasSum (term (f*g) z) (u*v) := by
  rw [productTerms,← hf.tsum_eq,← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm).of_norm.hasSum

theorem specializationIdentity {f : Series} {N D : K[X]} {α : K} {y : ℂ}
    (h : Represents f N D) (s : HasSum (term f (embed α)) y) :
    embed (D.eval α) * y = embed (N.eval α) := by
  have H := productSum (polynomialSum D α) s
  rw [h.2] at H
  exact H.unique (polynomialSum _ _)

theorem regularAt {f : Series} {α : K} {y : ℂ}
    (hr : f ∈ rational) (s : HasSum (term f (embed α)) y) :
    ∃ k, RegularValue f α k := by
  obtain ⟨N,D,h⟩ := hr
  obtain ⟨A,B,k,⟨a,b,eq⟩,_⟩ := reduced h
  have nz : B.eval α ≠ 0 := by
    intro hb
    have he := specializationIdentity k s
    rw [hb,map_zero,zero_mul] at he
    have ha := embed.injective (he.symm.trans (map_zero embed).symm)
    have t := congrArg (eval α) eq
    simp [eval_mul,ha,hb] at t
  exact ⟨A.eval α / B.eval α,A,B,k,nz,(div_mul_cancel₀ _ nz).symm⟩

theorem regularSum {f : Series} {α k : K} {y : ℂ} (h : RegularValue f α k)
    (s : HasSum (term f (embed α)) y) : y = embed k := by
  obtain ⟨N,D,h,hd,e⟩ := h
  have eq := specializationIdentity h s
  rw [e,map_mul,mul_comm (embed k)] at eq
  exact mul_left_cancel₀ ((_root_.map_ne_zero embed).mpr hd) eq

theorem linearSum {ι : Type} [Fintype ι] {f : ι → Series} {α : K} {y : ι → ℂ}
    (v : Values f α y) (c : ι → K) :
    HasSum (term (∑ i, c i • f i) (embed α)) (∑ i, embed (c i) * y i) := by
  have h := hasSum_sum (s := Finset.univ) (f := fun i n => embed (c i) * term (f i) (embed α) n)
    (a := fun i => embed (c i) * y i) (fun i _ => (v i).mul_left (embed (c i)))
  unfold term at *
  simpa only [map_sum,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,map_mul,
    Finset.sum_mul,mul_assoc] using h
end ArticleI
