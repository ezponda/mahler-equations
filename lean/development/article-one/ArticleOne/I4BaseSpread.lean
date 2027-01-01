import ArticleOne.I4BaseOnBasis
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K σ : Type} [Field K] [NumberField K] {a : ℕ}

def into (K : Type) [Field K] [NumberField K] (ha : 0 < a) : Away K a →+* K :=
  IsLocalization.Away.lift (a : 𝓞 K) (g := algebraMap (𝓞 K) K)
    (by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne'))

theorem intoInt (ha : 0 < a) (x : 𝓞 K) :
    into K ha (algebraMap (𝓞 K) (Away K a) x) = (x:K) :=
  IsLocalization.Away.lift_eq _ _ _

theorem compatible (τ : K →+* ℂ) (ha : 0 < a) :
    τ.comp (into K ha) = complex τ ha := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a : 𝓞 K))
  ext x
  simp [intoInt,complexInt]

theorem spread (s : Finset K) :
    ∃ (a : ℕ) (ha : 0 < a), ∀ x ∈ s, ∃ z, into K ha z = x := by
  obtain ⟨b,t⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) s
  let a := (Algebra.norm ℤ b.val).natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property))
  have v := Ideal.absNorm_mem (Ideal.span {b.val})
  rw [Ideal.absNorm_span_singleton,Ideal.mem_span_singleton] at v
  obtain ⟨y,e⟩ := v
  have u := IsLocalization.Away.algebraMap_isUnit (S := Away K a) (a:𝓞 K)
  refine ⟨a,ha,fun x hx => ?_⟩
  obtain ⟨w,hw⟩ := t x hx
  let f := algebraMap (𝓞 K) (Away K a)
  refine ⟨f (y*w)*↑(u.unit⁻¹),?_⟩
  apply (u.map (into K ha)).mul_right_cancel
  rw [← map_mul,mul_assoc,show ↑(u.unit⁻¹)*f (a:𝓞 K) = 1 from Units.inv_mul u.unit, mul_one]
  rw [intoInt,intoInt]
  change algebraMap (𝓞 K) K w = _ at hw
  change algebraMap (𝓞 K) K (y*w) = x*algebraMap (𝓞 K) K (a:𝓞 K)
  change (a:𝓞 K) = _ at e
  rw [map_mul,hw,Algebra.smul_def,e,map_mul]
  ring

theorem liftPoly [DecidableEq σ] (P : MvPolynomial σ K) (ha : 0 < a)
    (h : ∀ t ∈ P.support, ∃ z, into K ha z = P.coeff t) :
    ∃ A : MvPolynomial σ (Away K a), MvPolynomial.map (into K ha) A = P := by
  choose z hz using fun t : P.support => h t t.property
  refine ⟨∑ t : P.support, MvPolynomial.monomial t.val (z t),?_⟩
  rw [map_sum]
  simp_rw [MvPolynomial.map_monomial,hz]
  exact (Finset.sum_subtype P.support (fun _ => Iff.rfl) (fun t => MvPolynomial.monomial t (P.coeff t))).symm.trans P.as_sum.symm
end I4Base.Reduction
