import Exact.Rational
import Exact.Recurrence
import Exact.Cyclotomic
import Exact.Convergence

namespace I4Descenso.Specialization
open ArticleI Polynomial
noncomputable section

variable {E : Type*} [NormedField E]

def term (σ : ArticleI.K →+* E) (f : Series) (z : E) (n : ℕ) :=
  σ (PowerSeries.coeff n f) * z ^ n

def value (σ : ArticleI.K →+* E) (f : Series) (z : E) : E :=
  ∑' n, term σ f z n

def Converges (σ : ArticleI.K →+* E) (f : Series) :=
  ∀ z : E, ‖z‖ < 1 → Summable (fun n => ‖term σ f z n‖)

variable (σ : ArticleI.K →+* E)

theorem polynomialAbs (p : ArticleI.K[X]) (z : E) :
    Summable (fun n => ‖term σ (p : Series) z n‖) := by
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  simp [term, Polynomial.coeff_coe, notMem_support_iff.mp hn]

theorem polynomialSum (p : K[X]) (α : K) :
    HasSum (term σ (p : Series) (σ α)) (σ (p.eval α)) := by
  have h : ∀ n ∉ p.support, term σ (p : Series) (σ α) n = 0 := by
    intro n hn
    simp [term,Polynomial.coeff_coe,notMem_support_iff.mp hn]
  rw [eval_eq_sum,sum_def,map_sum]
  simpa only [term,Polynomial.coeff_coe,map_mul,map_pow] using hasSum_sum_of_ne_finset_zero h

theorem productTerms (f g : Series) (z : E) :
    term σ (f*g) z = fun n => ∑ p ∈ Finset.antidiagonal n, term σ f z p.1 * term σ g z p.2 := by
  funext n
  unfold term
  rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_mul,← Finset.mem_antidiagonal.mp hp,pow_add]
  ring

section Complete
variable [CompleteSpace E]

theorem productSum {f g : Series} {z u v : E} (hf : HasSum (term σ f z) u)
    (hg : HasSum (term σ g z) v)
    (af : Summable (fun n => ‖term σ f z n‖))
    (ag : Summable (fun n => ‖term σ g z n‖)) : HasSum (term σ (f*g) z) (u*v) := by
  rw [productTerms σ,← hf.tsum_eq,← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm af ag]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    af ag).of_norm.hasSum

theorem specializationIdentity {f : Series} {N D : K[X]} {α : K} {y : E}
    (h : Represents f N D) (s : HasSum (term σ f (σ α)) y)
    (a : Summable (fun n => ‖term σ f (σ α) n‖)) :
    σ (D.eval α) * y = σ (N.eval α) := by
  have H := productSum σ (polynomialSum σ D α) s (polynomialAbs σ D _) a
  rw [h.2] at H
  exact H.unique (polynomialSum σ _ _)

theorem regularAt {f : Series} {α : K} {y : E}
    (hr : f ∈ rational) (s : HasSum (term σ f (σ α)) y)
    (ab : Summable (fun n => ‖term σ f (σ α) n‖)) :
    ∃ k, RegularValue f α k := by
  obtain ⟨N,D,h⟩ := hr
  obtain ⟨A,B,k,⟨a,b,eq⟩,_⟩ := reduced h
  have nz : B.eval α ≠ 0 := by
    intro hb
    have he := specializationIdentity σ k s ab
    rw [hb,map_zero,zero_mul] at he
    have ha := σ.injective (he.symm.trans (map_zero σ).symm)
    have t := congrArg (eval α) eq
    simp [eval_mul,ha,hb] at t
  exact ⟨A.eval α / B.eval α,A,B,k,nz,(div_mul_cancel₀ _ nz).symm⟩

theorem regularSum {f : Series} {α k : K} {y : E} (h : RegularValue f α k)
    (s : HasSum (term σ f (σ α)) y)
    (ab : Summable (fun n => ‖term σ f (σ α) n‖)) : y = σ k := by
  obtain ⟨N,D,h,hd,e⟩ := h
  have eq := specializationIdentity σ h s ab
  rw [e,map_mul,mul_comm (σ k)] at eq
  exact mul_left_cancel₀ ((_root_.map_ne_zero σ).mpr hd) eq

end Complete

theorem linearSum {ι : Type} [Fintype ι] {f : ι → Series} {α : K} {y : ι → E}
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i)) (c : ι → K) :
    HasSum (term σ (∑ i, c i • f i) (σ α)) (∑ i, σ (c i) * y i) := by
  have h := hasSum_sum (s := Finset.univ) (f := fun i n => σ (c i) * term σ (f i) (σ α) n)
    (a := fun i => σ (c i) * y i) (fun i _ => (v i).mul_left (σ (c i)))
  unfold term at *
  simpa only [map_sum,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,map_mul,
    Finset.sum_mul,mul_assoc] using h
end
end I4Descenso.Specialization
