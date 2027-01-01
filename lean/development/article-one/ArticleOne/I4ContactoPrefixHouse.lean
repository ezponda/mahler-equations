import ArticleOne.I4ContactoRatio
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]
    {s : Constants} {α : K} {τ : I → Series} {m : ℕ}

theorem prefixHouse (sub : (s : Set K) ⊆ L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {τ : I → Series} {m : ℕ} (a : CommonFraction s α m τ),
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ B^m ∧
      ∀ i, ∃ x : L, (x:K) = Q*((a.N i).eval α / a.D.eval α) ∧
        IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B^m := by
  obtain ⟨D,B,p,b,h⟩ := fieldWeights s L sub
  let T := (D:ℝ)*B
  have t : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast p) (by linarith)
  let e := Module.finrank ℚ L
  refine ⟨T^(e+1),one_le_pow₀ t,?_⟩
  intro τ m a
  have rep (y : K) (w : Weight s m y) :
      ∃ x : L, (x:K) = (D:K)^m*y ∧ IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ T^m := by
    obtain ⟨z,rfl,i,l⟩ := h m y w
    refine ⟨(D:L)^m*z,?_,i,?_⟩
    · change L.val ((D:L)^m*z) = _
      rw [map_mul,map_pow,map_natCast];rfl
    intro σ
    rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    unfold T
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (l σ) (by positivity)
  obtain ⟨x,xe,ix,hx⟩ := rep _ a.denCost
  have nx : x ≠ 0 := by
    intro z
    rw [z] at xe
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.ne')) a.regular xe.symm
  obtain ⟨Q,q,small,int,conj⟩ := ratioBudget x ix nx (one_le_pow₀ t) hx
  have eq : (T^(e+1))^m = (T^m)^e*T^m := by rw [← pow_mul,Nat.mul_comm,pow_mul,pow_succ]
  have tm := one_le_pow₀ (n:=m) t
  refine ⟨Q,q,?_,?_⟩
  · rw [eq]
    exact small.trans (le_mul_of_one_le_right (by positivity) tm)
  intro i
  obtain ⟨z,ze,iz,hz⟩ := rep _ (a.numCost i)
  refine ⟨((Q:L)/x)*z,?_,int.mul iz,?_⟩
  · change L.val (((Q:L)/x)*z) = _
    rw [map_mul,map_div₀,map_natCast]
    change (Q:K)/(x:K)*(z:K) = _
    rw [xe,ze]
    have := a.regular
    have nd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
    field_simp
  intro σ
  rw [map_mul,norm_mul,eq]
  exact mul_le_mul (conj σ) (hz σ) (norm_nonneg _) (by
    have := one_le_pow₀ (n:=m) t
    positivity)
