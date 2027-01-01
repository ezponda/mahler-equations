import ArticleIFrozen
noncomputable section
namespace I4Base.Reduction
open NumberField
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {p : ℕ}

theorem overPrime (K : Type) [Field K] [NumberField K] (hp : Nat.Prime p) :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.under ℤ = Ideal.span {(p:ℤ)} := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p:ℤ)}
  letI : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have b : Ideal.under ℤ (⊥ : Ideal (𝓞 K)) ≤ P := by
    intro x h
    change algebraMap ℤ (𝓞 K) x ∈ (⊥ : Ideal (𝓞 K)) at h
    rw [Ideal.mem_bot] at h
    have z : x = 0 := by simpa using h
    rw [z]; exact P.zero_mem
  obtain ⟨Q,_,pr,u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P _ b
  refine ⟨Q,?_,u⟩
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap ℤ (𝓞 K)) _ Q
  · change (Q.under ℤ).IsMaximal
    rw [u]; infer_instance
  · exact Algebra.IsIntegral.isIntegral

theorem charOver (Q : Ideal (𝓞 K)) (h : Q.under ℤ = Ideal.span {(p:ℤ)}) :
    CharP ((𝓞 K) ⧸ Q) p := by
  constructor
  intro n
  have t : (n:ℤ) ∈ Q.under ℤ ↔ p ∣ n := by
    rw [h,Ideal.mem_span_singleton,Int.natCast_dvd_natCast]
  change algebraMap ℤ (𝓞 K) (n:ℤ) ∈ Q ↔ _ at t
  rw [← Ideal.Quotient.eq_zero_iff_mem] at t
  simpa using t

theorem normSurvives {k : Type} [Field k] [CharP k p] (r : 𝓞 K →+* k)
    {x : 𝓞 K} (h : ¬ p ∣ (Algebra.norm ℤ x).natAbs) : r x ≠ 0 := by
  intro e
  have v := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton,Ideal.mem_span_singleton] at v
  obtain ⟨y,hy⟩ := v
  apply h
  rw [← CharP.cast_eq_zero_iff k p,← map_natCast r,hy,map_mul,e,zero_mul]
end I4Base.Reduction
