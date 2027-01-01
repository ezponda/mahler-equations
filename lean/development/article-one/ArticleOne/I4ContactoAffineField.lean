import ArticleOne.I4ContactoAffineHouse
open ArticleI Finset NumberField MvPolynomial Real
open scoped Classical
namespace I4Contacto.AffineClassBasis
noncomputable section

variable {I : Type} [Fintype I] {f : I → Series} {α : K} {B : Finset I}
    (A : AffineClassBasis f α B)

def constants : Finset K :=
  univ.image A.offset ∪ (univ : Finset (I × ↥B)).image (fun j => A.coordinate j.1 j.2)

variable (L : IntermediateField ℚ K)

def rowOver (hs : (A.constants : Set K) ⊆ L) (i : I) : MvPolynomial ↥B L :=
  C (⟨A.offset i,hs (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩ : L) +
    ∑ j : ↥B, C (⟨A.coordinate i j,
      hs (mem_union_right _ (mem_image_of_mem (fun j : I × ↥B => A.coordinate j.1 j.2) (mem_univ (i,j))))⟩ : L) * X j

theorem mapRowOver (hs : (A.constants : Set K) ⊆ L) (i : I) :
    MvPolynomial.map L.val.toRingHom (A.rowOver L hs i) = A.row i := by
  simp [rowOver,row]

theorem mapSubstituteInteger (hs : (A.constants : Set K) ⊆ L) (P : MvPolynomial I ℤ) :
    MvPolynomial.map L.val.toRingHom (eval₂Hom (Int.castRingHom (MvPolynomial ↥B L)) (A.rowOver L hs) P) =
      A.substitute (MvPolynomial.map (Int.castRingHom K) P) := by
  rw [map_eval₂Hom]
  change _ = eval₂Hom (algebraMap K (MvPolynomial ↥B K)) A.row (MvPolynomial.map (Int.castRingHom K) P)
  rw [eval₂Hom_map_hom]
  rw [show (MvPolynomial.map L.val.toRingHom).comp (Int.castRingHom (MvPolynomial ↥B L)) =
    (algebraMap K (MvPolynomial ↥B K)).comp (Int.castRingHom K) from Subsingleton.elim _ _]
  simp_rw [A.mapRowOver L hs]

theorem integralHouse [NumberField L] (hs : (A.constants : Set K) ⊆ L) (u : ℕ) :
    ∃ (D : ℕ) (W : ℝ), 0 < D ∧ 1 ≤ W ∧ ∀ P : MvPolynomial I ℤ, P.totalDegree ≤ u →
      IntegralHouse L (C (D:K) * A.substitute (MvPolynomial.map (Int.castRingHom K) P)) (W*exp (height51 P)) := by
  obtain ⟨D,W,pD,pW,h⟩ := substitutionHouse L (A.rowOver L hs) u
  refine ⟨D,W,pD,pW,fun P degree => ?_⟩
  have v := h P degree
  rw [map_mul,map_C,map_natCast,A.mapSubstituteInteger L hs] at v
  exact v

end
end I4Contacto.AffineClassBasis

namespace I4Contacto

theorem commonField (s : Finset K) :
    ∃ L : IntermediateField ℚ K, NumberField L ∧ (s : Set K) ⊆ L := by
  let L := IntermediateField.adjoin ℚ (s : Set K)
  have f : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : FiniteDimensional ℚ L := f
  exact ⟨L,⟨⟩,IntermediateField.subset_adjoin _ _⟩
