import AppendixA.HilbertLower.Dim

/-!
# Isolation over a field containing `C[t]` (mult.tex 292–304, in the form used here)

`ι : C[t] → F` injective, `ρ : C[x] → F[x]` the coefficient map, `ℓ_j = ρ(ẑ_j) − ι(t_j)`. For every
zero `a ∈ F^σ` of `ρ(⨅S)` and of the `ℓ_j`, the maximal ideal of `a` is a minimal prime of
`(ρ(F), ℓ)`: the contraction of `m_a` is a component `p ∈ S` (going up over `C[t]`), any prime
`Q ⊆ m_a` over `(ρ F, ℓ)` contracts to `p`, and `F[x]/Q` is integral over `F`, so `Q = m_a`.
-/

namespace A186

open MvPolynomial A152 A158 A160 A163 A173

noncomputable section

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ] {F : Type*} [Field F] {e : ℕ}
  (ι : MvPolynomial (Fin e) k →+* F)

/-- `ρ : k[x] → F[x]`. -/
abbrev rho : MvPolynomial σ k →+* MvPolynomial σ F := map (ι.comp (algebraMap k _))

/-- `ℓ_j = ρ(ẑ_j) − ι(t_j)`. -/
abbrev ell (zh : Fin e → MvPolynomial σ k) (j : Fin e) : MvPolynomial σ F :=
  rho ι (zh j) - MvPolynomial.C (ι (X j))

lemma eval_rho_aeval (zh : Fin e → MvPolynomial σ k) (a : σ → F)
    (haz : ∀ j, eval a (rho ι (zh j)) = ι (X j)) (h : MvPolynomial (Fin e) k) :
    eval a (rho ι (aeval zh h)) = ι h := by
  have : ((eval a).comp (rho ι)).comp
      (aeval zh : MvPolynomial (Fin e) k →ₐ[k] MvPolynomial σ k).toRingHom = ι := by
    ext x
    · simp [rho]
    · simpa using haz _
  exact congrArg (fun φ : MvPolynomial (Fin e) k →+* F => φ h) this

variable {ι}

/-- Isolation of the zeros of `I_F` (mult.tex 292–304, in the form used here). -/
theorem isolated (hι : Function.Injective ι) (Fs : Finset (MvPolynomial σ k))
    {S : Finset (Ideal (MvPolynomial σ k))}
    (hS : (↑S : Set (Ideal (MvPolynomial σ k))) ⊆ (Ideal.span (Fs : Set (MvPolynomial σ k))).minimalPrimes)
    (zh : Fin e → MvPolynomial σ k)
    (hint : ∀ a : MvPolynomial σ k ⧸ S.inf id,
      (aeval fun j => Ideal.Quotient.mk (S.inf id) (zh j) :
        MvPolynomial (Fin e) k →ₐ[k] _).toRingHom.IsIntegralElem a)
    (hind : ∀ p ∈ S, ∀ h : MvPolynomial (Fin e) k, aeval zh h ∈ p → h = 0)
    (a : σ → F) (haI : ∀ f ∈ S.inf id, eval a (rho ι f) = 0)
    (haz : ∀ j, eval a (rho ι (zh j)) = ι (X j)) :
    RingHom.ker (eval a : MvPolynomial σ F →+* F) ∈
      (Ideal.span (rho ι '' (Fs : Set (MvPolynomial σ k)) ∪ Set.range (ell ι zh))).minimalPrimes := by
  classical
  set I := S.inf id with hI
  set m := RingHom.ker (eval a : MvPolynomial σ F →+* F) with hm
  set J' := Ideal.span (rho ι '' (Fs : Set (MvPolynomial σ k)) ∪ Set.range (ell ι zh)) with hJ'
  have hmp : m.IsPrime := RingHom.ker_isPrime _
  have hmtop : m ≠ ⊤ := hmp.ne_top
  have hFsp : ∀ p ∈ S, ∀ f ∈ Fs, f ∈ p := fun p hp f hf =>
    (hS hp).1.2 (Ideal.subset_span hf)
  have hFsI : ∀ f ∈ Fs, f ∈ I := fun f hf => by
    rw [hI, Submodule.mem_finsetInf]
    exact fun p hp => hFsp p hp f hf
  have hJm : J' ≤ m := by
    rw [hJ', Ideal.span_le]
    rintro _ (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
    · exact haI f (hFsI f hf)
    · show eval a (ell ι zh j) = 0
      rw [map_sub, haz, eval_C, sub_self]
  -- the contraction of `m_a`
  set Pa := m.comap (rho ι) with hPa
  have hPap : Pa.IsPrime := Ideal.comap_isPrime _ _
  have hIPa : I ≤ Pa := fun f hf => haI f hf
  obtain ⟨p, hpS, hpPa⟩ := (Ideal.IsPrime.inf_le' hPap).mp hIPa
  have hpp : p.IsPrime := (hS hpS).1.1
  have hPa_eq : Pa = p := by
    refine le_antisymm (fun x hx => ?_) hpPa
    by_contra hxp
    have hr0 : Ideal.Quotient.mk p x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hrI : Ideal.Quotient.mk p x ∈ Pa.map (Ideal.Quotient.mk p) := Ideal.mem_map_of_mem _ hx
    obtain ⟨P, hP, hPx⟩ := integral_mod (Finset.inf_le (f := id) hpS) zh hint (Ideal.Quotient.mk p x)
    have hne := Ideal.comap_ne_bot_of_root_mem (f := phiP zh p) hr0 hrI hP.ne_zero hPx
    obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Ideal.mem_comap, RingHom.comp_apply] at hh
    have hh' : (aeval zh : MvPolynomial (Fin e) k →ₐ[k] _) h ∈ Pa :=
      (Ideal.mem_quotient_iff_mem hpPa).mp hh
    have : eval a (rho ι (aeval zh h)) = 0 := hh'
    rw [eval_rho_aeval ι zh a haz] at this
    exact hh0 (hι (by rw [this, map_zero]))
  refine ⟨⟨hmp, hJm⟩, fun Q hQ hQm => ?_⟩
  obtain ⟨hQp, hJQ⟩ := hQ
  -- the contraction of `Q` is `p`
  have hpQ : p ≤ Q.comap (rho ι) := by
    have hle : Q.comap (rho ι) ≤ p := hPa_eq ▸ Ideal.comap_mono hQm
    have hFQ : Ideal.span (Fs : Set (MvPolynomial σ k)) ≤ Q.comap (rho ι) := by
      rw [Ideal.span_le]
      intro f hf
      exact hJQ (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))
    exact (hS hpS).2 ⟨Ideal.comap_isPrime _ _, hFQ⟩ hle
  have hIQ : I ≤ Q.comap (rho ι) := (Finset.inf_le (f := id) hpS).trans hpQ
  -- `F[x]/Q` is integral over `F`
  have hcomp : ((Ideal.Quotient.mk Q).comp (rho ι)).comp
      (aeval zh : MvPolynomial (Fin e) k →ₐ[k] MvPolynomial σ k).toRingHom =
        (algebraMap F (MvPolynomial σ F ⧸ Q)).comp ι := by
    ext x
    · show Ideal.Quotient.mk Q (rho ι (aeval zh (C x))) = algebraMap F _ (ι (C x))
      rw [aeval_C, MvPolynomial.algebraMap_eq (σ := σ) (R := k), rho, map_C]
      rfl
    · have hl : ell ι zh x ∈ Q := hJQ (Ideal.subset_span (Or.inr ⟨x, rfl⟩))
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hl
      show Ideal.Quotient.mk Q (rho ι (aeval zh (X x))) = algebraMap F _ (ι (X x))
      rw [aeval_X, hl, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
  have hXint : ∀ i : σ, IsIntegral F (Ideal.Quotient.mk Q (X i)) := by
    intro i
    obtain ⟨P, hP, hPx⟩ := hint (Ideal.Quotient.mk I (X i))
    have h1 : Polynomial.eval₂ (aeval zh : MvPolynomial (Fin e) k →ₐ[k] _).toRingHom (X i) P ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
      convert hPx using 2
      ext x
      · show Ideal.Quotient.mk I (aeval zh (C x)) = aeval (fun j => Ideal.Quotient.mk I (zh j)) (C x)
        rw [aeval_C, aeval_C, ← Ideal.Quotient.mk_algebraMap]
      · simp
    have h2 := hIQ h1
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply,
      Polynomial.hom_eval₂, RingHom.comp_apply, map_X, hcomp] at h2
    refine ⟨P.map ι, hP.map ι, ?_⟩
    rw [Polynomial.eval₂_map]
    exact h2
  have hint' : Algebra.IsIntegral F (MvPolynomial σ F ⧸ Q) := ⟨fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (hXint i)⟩
  have : Nontrivial (MvPolynomial σ F ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQp.ne_top
  have : IsDomain (MvPolynomial σ F ⧸ Q) := Ideal.Quotient.isDomain Q
  have hfield : IsField (MvPolynomial σ F ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap F _).injective).mp (Field.toIsField F)
  have hQmax : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
  rw [hQmax.eq_of_le hmtop hQm]

end

end A186
