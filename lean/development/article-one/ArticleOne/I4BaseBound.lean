import ArticleOne.I4BaseDegreeChoice
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K}

theorem sizeBound (hs : PrimeSet S) (x : S →₀ ℕ) : 2^size x ≤ index S x := by
  rw [size,index,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun i _ => Nat.pow_le_pow_left (hs i i.property).two_le _)

theorem nonnegWeight (hs : PrimeSet S) (x : S →₀ ℕ) : 0 ≤ weight (primes S) x := by
  rw [← logIndex hs]
  exact log_nonneg (by exact_mod_cast indexPos hs x)

theorem Model.growth (w : Model B) (hs : PrimeSet S) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ (τ : K →+* ℂ) i x,
    ‖τ (coeff x (B i))‖ ≤ C*(index S x:ℝ)^k := by
  obtain ⟨u,C,cp,h⟩ := presentation w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨C,k,cp,fun τ i x => ?_⟩
  let t : K →ₐ[ℚ] ℂ := τ.toRatAlgHom
  obtain ⟨y,e,b⟩ := h i (size x + 1) x (Nat.lt_succ_self _)
  have f := congrArg (into K w.ha) e
  rw [map_mul,map_pow,map_pow,map_natCast,intoInt,← coeff_map,w.link] at f
  have g : ‖τ ((((w.a:K)^u)^(size x+1))*coeff x (B i))‖ ≤ C^(size x+1) := by
    rw [f]; exact b t
  rw [map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_pow,norm_pow,Complex.norm_natCast] at g
  have a : (1:ℝ) ≤ w.a := by exact_mod_cast w.ha
  have l := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_pow₀ a))).trans g
  apply l.trans
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans cp)
  apply (pow_le_pow_left₀ (zero_le_one.trans cp) hk.le (size x)).trans
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast sizeBound hs x) _
end I4Base.Reduction
