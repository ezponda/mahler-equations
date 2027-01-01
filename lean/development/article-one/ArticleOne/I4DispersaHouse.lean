import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaCramer
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real I4Base.Reduction
open scoped NumberField Classical
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

def IntegralHouse (x : K) (L : ℝ) :=
  ∃ y : 𝓞 K, (y : K) = x ∧ ∀ τ : K →ₐ[ℚ] ℂ, ‖τ y‖ ≤ exp L

theorem detIntegral (A : Matrix ι ι K) (L : ℝ) (h : ∀ i j, IntegralHouse (A i j) L) :
    IntegralHouse A.det ((Fintype.card ι:ℝ)*(Fintype.card ι+L)) := by
  unfold IntegralHouse at h
  choose B e bound using h
  let T := Matrix.of B
  refine ⟨T.det,?_,fun τ => ?_⟩
  · change algebraMap (𝓞 K) K T.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => e i j)
  · let r := τ.toRingHom.comp (algebraMap (𝓞 K) K)
    change ‖r T.det‖ ≤ _
    rw [RingHom.map_det]
    exact detHouse _ L (fun i j => bound i j τ)

theorem normFactor {x : K} {L : ℝ} (pos : 0 ≤ L)
    (nz : x ≠ 0) (h : IntegralHouse x L) :
    ∃ (q : ℕ) (y : 𝓞 K), 0 < q ∧ (q : ℝ) ≤ exp (nEmb K * L) ∧
      (q : K) = x*y ∧ ∀ τ : K →ₐ[ℚ] ℂ, ‖τ y‖ ≤ exp (nEmb K * L) := by
  obtain ⟨z,rfl,bound⟩ := h
  have zne : z ≠ 0 := by intro e; simp [e] at nz
  have v := Ideal.absNorm_mem (Ideal.span {z})
  rw [Ideal.absNorm_span_singleton,Ideal.mem_span_singleton] at v
  obtain ⟨y,hy⟩ := v
  let q := (Algebra.norm ℤ z).natAbs
  have eq : (q : K) = (z : K)*y := by
    simpa [q] using congrArg (algebraMap (𝓞 K) K) hy
  have prod : (q : ℝ) = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ z‖ := normProd z
  have le (s : Finset (K →ₐ[ℚ] ℂ)) : (∏ τ ∈ s, ‖τ z‖) ≤ exp (nEmb K * L) := by
    apply (prod_le_prod₀ (s := s) (fun τ _ => norm_nonneg (τ z)) (fun τ _ => bound τ)).trans
    rw [prod_const,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ s)) pos)
  refine ⟨q,y,Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr zne),prod.trans_le (le _),eq,?_⟩
  intro τ
  have val := congrArg (fun t => ‖τ t‖) eq
  simp only [map_natCast,Complex.norm_natCast,map_mul,norm_mul] at val
  rw [prod,← mul_prod_erase _ _ (mem_univ τ)] at val
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr ((map_ne_zero τ).mpr nz)) val).symm.trans_le (le _)
structure DenHouse {α : Type} (x : α → K) (L : ℝ) where
  q : ℕ
  pos : 0 < q
  bound : (q : ℝ) ≤ exp L
  scaled : ∀ i, IntegralHouse (q*x i) L

theorem DenHouse.house {α : Type} {x : α → K} {L : ℝ} (h : DenHouse x L)
    (i : α) (τ : K →ₐ[ℚ] ℂ) : ‖τ (x i)‖ ≤ exp L := by
  obtain ⟨y,e,b⟩ := h.scaled i
  have t := b τ
  rw [e,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at t
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast h.pos : (1:ℝ) ≤ h.q)).trans t

theorem commonQuotient {α : Type} {x : α → K} {z : K} {L : ℝ} (pos : 0 ≤ L)
    (nz : z ≠ 0) (h : IntegralHouse z L) (num : ∀ i, IntegralHouse (z*x i) L) :
    Nonempty (DenHouse x ((nEmb K + (1:ℝ))*L)) := by
  obtain ⟨q,y,hq,bq,e,by'⟩ := normFactor pos nz h
  refine ⟨⟨q,hq,bq.trans (Real.exp_le_exp.mpr (by linarith)),fun i => ?_⟩⟩
  obtain ⟨a,ea,ba⟩ := num i
  refine ⟨y*a,?_,fun τ => ?_⟩
  · change (y:K)*(a:K) = _
    rw [ea,e]
    ring
  · change ‖τ ((y:K)*(a:K))‖ ≤ _
    rw [map_mul,norm_mul,add_mul,one_mul,Real.exp_add]
    exact mul_le_mul (by' τ) (ba τ) (norm_nonneg _) (exp_pos _).le
end I4Dispersa
