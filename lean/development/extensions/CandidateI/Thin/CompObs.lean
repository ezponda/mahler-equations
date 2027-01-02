import CandidateI.Thin.CompClasses

/-!
# `R_d` does not depend on repeated coordinates

Article I, Section `thinranksec` (`papers/I/thin.tex`): `ob(A) = (⟨A⟩_𝒞)_{𝒞 ∈ 𝔆}` is indexed by
the observed packets. The formal `ob (pk 𝒫 G J₀)` has one coordinate per element `m ≤ J₀` of
`𝒫`, reading the packet `pk m` of `m`; several coordinates may read the same packet.
`finrank_span_ob_comp`: if `C = C' ∘ π` with `π` surjective, the spans of the observations of
any family of series have the same dimension (the map `ξ ↦ ξ ∘ π` is injective).
`finrank_span_ob_pk`: the dimension computed with `ob (pk 𝒫 G J₀)` equals the one computed with
one coordinate per packet of `𝔆 = {pk m : m ∈ 𝒫, m ≤ J₀}` (each `pk m` is a packet with minimum
`≤ J₀`, and each such packet is `pk` of its minimum, by `pk_props`). This is the bridge recorded
as missing in the earlier reports: `R_d` of `thinrank_printed` and later statements is the
printed `R_d`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries

variable {K : Type*} [Field K]

theorem finrank_span_ob_comp {ι κ β : Type*} (C' : κ → Finset ℕ) (π : ι → κ)
    (hπ : Function.Surjective π) (α : K) (col : β → K⟦X⟧) :
    finrank K (Submodule.span K (Set.range fun p => ob (C' ∘ π) α (col p))) =
      finrank K (Submodule.span K (Set.range fun p => ob C' α (col p))) := by
  have h : ∀ A, ob (C' ∘ π) α A = LinearMap.funLeft K K π (ob C' α A) := fun A => by
    funext c
    simp only [ob_apply, LinearMap.funLeft_apply, Function.comp_apply]
  have hr : (Set.range fun p => ob (C' ∘ π) α (col p)) =
      (LinearMap.funLeft K K π) '' (Set.range fun p => ob C' α (col p)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p => h (col p))
  rw [hr, Submodule.span_image]
  exact (Submodule.equivMapOfInjective _
    (LinearMap.funLeft_injective_of_surjective K K π hπ) _).finrank_eq.symm

/-- `R_d` with one coordinate per observed packet. -/
theorem finrank_span_ob_pk {β : Type*} (Pf : Finset ℕ) (G J0 : ℝ) (α : K) (col : β → K⟦X⟧) :
    finrank K (Submodule.span K (Set.range fun p => ob (pk Pf G J0) α (col p))) =
      finrank K (Submodule.span K (Set.range fun p =>
        ob (fun 𝒞 : ↥(Finset.univ.image (pk Pf G J0)) => (𝒞 : Finset ℕ)) α (col p))) := by
  have hπ : Function.Surjective fun m : ↥(obsIdx Pf J0) =>
      (⟨pk Pf G J0 m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ :
        ↥(Finset.univ.image (pk Pf G J0))) := by
    rintro ⟨𝒞, h𝒞⟩
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp h𝒞
    exact ⟨m, rfl⟩
  exact finrank_span_ob_comp (fun 𝒞 : ↥(Finset.univ.image (pk Pf G J0)) => (𝒞 : Finset ℕ)) _ hπ
    α col

end CandidateI.Thin.Comp
