import CandidateI.Thin.Invariance

/-!
# Lemma `thininv`(c): enlarging `S`

Article I, Lemma `thininv`(c) (`papers/I/thin.tex`). For `S ⊂ S'`, the elements of `U` are
symbols over `S'` with the same coefficients (Lemma `seed`); in the model of
`CandidateI.Thin.Invariance` an exponent `a ∈ ℕ^S` becomes `a ∈ ℕ^{S'}` with zero new entries
(`Finsupp.embDomain`), and `dil_embDomain` shows that the dilation `s(a)` is unchanged, so the
support set `𝒮(U)` is the same set of integers over `S` and over `S'`. The content of (c) is then
`limSupport_extend`: for a set `T` of positive `S`-smooth integers, `Λ_{S'}(T)` is the image of
`Λ_S(T)` under the inclusion `Δ_S ⊂ Δ_{S'}` that sets the new coordinates to zero (`extZero`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology

variable {S S' : Finset ℕ} (hSS : S ⊆ S')

/-- The inclusion `S ↪ S'`. -/
def incl : S ↪ S' := ⟨fun ℓ => ⟨ℓ, hSS ℓ.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩

/-- The dilation of an exponent does not change when `S` is enlarged. -/
theorem dil_embDomain (a : S →₀ ℕ) : dil S' (a.embDomain (incl hSS)) = dil S a := by
  unfold dil
  rw [Finsupp.prod_embDomain]
  rfl

/-- Extension by zero `ℝ^S → ℝ^{S'}` (the inclusion `Δ_S ⊂ Δ_{S'}`). -/
noncomputable def extZero (y : S → ℝ) : S' → ℝ := fun q =>
  if h : (q : ℕ) ∈ S then y ⟨q, h⟩ else 0

/-- Restriction `ℝ^{S'} → ℝ^S`. -/
def restr (z : S' → ℝ) : S → ℝ := fun ℓ => z ⟨ℓ, hSS ℓ.2⟩

theorem continuous_extZero : Continuous (extZero (S := S) (S' := S')) := by
  refine continuous_pi fun q => ?_
  by_cases h : (q : ℕ) ∈ S
  · simp only [extZero, h, dite_true]
    exact continuous_apply _
  · simp only [extZero, h, dite_false]
    exact continuous_const

theorem continuous_restr : Continuous (restr hSS) :=
  continuous_pi fun _ => continuous_apply _

theorem restr_extZero (y : S → ℝ) : restr hSS (extZero y) = y := by
  funext ℓ
  simp [restr, extZero, ℓ.2]

theorem range_extZero :
    Set.range (extZero (S := S) (S' := S')) = {z | extZero (restr hSS z) = z} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    show extZero (restr hSS (extZero y)) = extZero y
    rw [restr_extZero]
  · intro hz
    exact ⟨restr hSS z, hz⟩

include hSS in
theorem isClosed_range_extZero : IsClosed (Set.range (extZero (S := S) (S' := S'))) := by
  rw [range_extZero hSS]
  exact isClosed_eq (continuous_extZero.comp (continuous_restr hSS)) continuous_id

/-- `x_{S'}(s)` is `x_S(s)` extended by zero, for `S`-smooth `s`. -/
theorem xvec_extend {s : ℕ} (hs : s.primeFactors ⊆ S) : xvec S' s = extZero (xvec S s) := by
  funext q
  by_cases h : (q : ℕ) ∈ S
  · simp only [extZero, h, dite_true, xvec]
  · have h0 : s.factorization (q : ℕ) = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun hq => h (hs hq)
    simp only [extZero, h, dite_false, xvec, h0, Nat.cast_zero, zero_mul, zero_div]

include hSS in
/-- **Lemma `thininv`(c)**: `Λ_{S'}` is the image of `Λ_S` under the inclusion `Δ_S ⊂ Δ_{S'}`. -/
theorem limSupport_extend {T : Set ℕ} (hT : ∀ s ∈ T, s.primeFactors ⊆ S) :
    limSupport S' T = extZero '' limSupport S T := by
  have heq : xvec S' =ᶠ[atTop ⊓ 𝓟 T] (extZero ∘ xvec S) := by
    filter_upwards [mem_inf_of_right (mem_principal_self T)] with s hs using
      xvec_extend (hT s hs)
  have hmap : map (xvec S') (atTop ⊓ 𝓟 T) = map (extZero ∘ xvec S) (atTop ⊓ 𝓟 T) :=
    map_congr heq
  ext z
  constructor
  · intro hz
    change MapClusterPt z (atTop ⊓ 𝓟 T) (xvec S') at hz
    have hz' : MapClusterPt z (atTop ⊓ 𝓟 T) (extZero ∘ xvec S) := by
      unfold MapClusterPt at hz ⊢
      rw [← hmap]
      exact hz
    have hrange : z ∈ Set.range (extZero (S := S) (S' := S')) := by
      have hmem : Set.range (extZero (S := S) (S' := S')) ∈
          map (extZero ∘ xvec S) (atTop ⊓ 𝓟 T) :=
        Filter.mem_map.mpr (Filter.univ_mem' fun s => ⟨xvec S s, rfl⟩)
      have := ClusterPt.mem_closure_of_mem hz' _ hmem
      rwa [(isClosed_range_extZero hSS).closure_eq] at this
    obtain ⟨y, rfl⟩ := hrange
    refine ⟨y, ?_, rfl⟩
    have h1 := hz'.continuousAt_comp (continuous_restr hSS).continuousAt
    rw [restr_extZero] at h1
    have e : restr hSS ∘ (extZero ∘ xvec S) = xvec S := by
      funext s
      exact restr_extZero hSS _
    rw [e] at h1
    exact h1
  · rintro ⟨y, hy, rfl⟩
    change MapClusterPt y (atTop ⊓ 𝓟 T) (xvec S) at hy
    have h1 := hy.continuousAt_comp (continuous_extZero (S := S) (S' := S')).continuousAt
    change MapClusterPt (extZero y) (atTop ⊓ 𝓟 T) (xvec S')
    unfold MapClusterPt at h1 ⊢
    rw [hmap]
    exact h1

end CandidateI.Thin.Fam
