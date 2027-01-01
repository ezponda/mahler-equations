import Core.Inc155
namespace II155
open Polynomial
theorem polyFixed {C K A : Type} [Field C] [Field K] [Field A] [IsAlgClosed C]
    [Algebra K A] [Algebra.IsAlgebraic K A] (c : C →+* K) (f : K →+* K) (g : A →+* A)
    (comm : ∀ x, g (algebraMap K A x) = algebraMap K A (f x))
    (fixed : ∀ x, f x = x → ∃ z, x = c z) (x : A) (hx : g x = x) :
    ∃ z, x = algebraMap K A (c z) := by
  let P := minpoly K x
  have pm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have e : g.comp (algebraMap K A) = (algebraMap K A).comp f := RingHom.ext comm
  have root : P.eval₂ (algebraMap K A) x = 0 := minpoly.aeval _ _
  have mapped := congrArg g root
  rw [hom_eval₂,e,hx,← eval₂_map,map_zero] at mapped
  have eq : P.map f = P := eq_of_monic_of_dvd_of_natDegree_le pm (pm.map f)
    (minpoly.dvd K x mapped) (natDegree_map_eq_of_injective f.injective P).le
  have lift : P ∈ lifts c := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have H := congrArg (fun Q : K[X] => Q.coeff n) eq
    rw [coeff_map] at H
    obtain ⟨z,h⟩ := fixed _ H
    exact ⟨z,h.symm⟩
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp lift
  have qm := monic_of_injective c.injective (hQ.symm ▸ pm)
  have r : (Q.map ((algebraMap K A).comp c)).IsRoot x := by
    rw [IsRoot.def,eval_map,← eval₂_map,hQ,root]
  obtain ⟨z,h⟩ := (IsAlgClosed.splits Q).mem_range_of_isRoot qm.ne_zero r
  exact ⟨z,h.symm⟩
