import ArticleOne.I4BaseSeedBoxValues

noncomputable section
namespace I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical Polynomial
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {h : Option Label} {f : Series}

theorem rationalOnDisc {F : Series} (hr : F ∈ rational) (cv : Converges F) :
    ∃ r : Disc.Regular embed, Disc.series embed r = F := by
  obtain ⟨n,d,eq⟩ := hr
  obtain ⟨n,d,eq,cop,_⟩ := reduced eq
  have dn : d ≠ 0 := fun z => eq.1 (by rw [z,Polynomial.eval_zero])
  have quotient (z : ℂ) (hz : ‖z‖ < 1) (nz : d.eval₂ embed z ≠ 0) :
      Disc.value embed F z = n.eval₂ embed z / d.eval₂ embed z := by
    rw [eq_div_iff nz,mul_comm]
    exact Disc.productValue embed d n F z (cv z hz) eq.2
  obtain ⟨a,hs,_⟩ := Disc.realize embed n d dn cop (Disc.value embed F)
    (Disc.valueContinuous embed F cv) quotient F eq.2
  exact ⟨a,hs⟩

theorem rhsInLocalization (hs : PrimeSet S) (i : Grid N × Fin m) :
    ∃ r : Disc.Regular embed, Disc.series embed r = rhs h N m i :=
  rationalOnDisc (rhsRational hs (Operators.eulerLabel i.2.val h) i.1.val) (rhsConverges hs i)

theorem formalScalar {L : Type} [Field L] [Algebra K L] (k : K) :
    Functional.formalMap (K := K) (L := L) (algebraMap K Series k) =
      CoeffExtension.rationalLaurent (K := L) (Functional.constMap (L := L) k) := by
  have h := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed)
    (algebraMap K[X] (Disc.Regular embed) (Polynomial.C k))
  change Functional.formalMap (K := K) (L := L)
      (Disc.series embed (algebraMap K[X] (Disc.Regular embed) (Polynomial.C k))) =
    CoeffExtension.rationalLaurent (K := L)
      (Functional.regularMap embed (algebraMap K[X] (Disc.Regular embed) (Polynomial.C k))) at h
  rw [Disc.series_poly,Polynomial.coe_C,Functional.regularMap,IsLocalization.lift_eq] at h
  simpa only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply,Functional.constMap,
    RingHom.comp_apply] using h

/-- Functional rank and interior generators for every Euler order in the box,
using the normalized jets before multiplying by the dilation factors. -/
theorem jetsFunctional (hs : PrimeSet S) (sn : S.Nonempty) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) :
    ∃ r : Grid N × Fin m → Disc.Regular embed,
      (∀ i, Disc.series embed (r i) = rhs h N m i) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        letI : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
        let y := fun i => Functional.formalMap (K := K) (L := L) (jets N f m i)
        let w := fun (j : Fin m) (p : S) => Functional.constMap (L := L) (jetWeight S j.val p)
        let b := fun i => Functional.regularMap (L := L) embed (r i)
        AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) ∧
          IntermediateField.adjoin (Functional.Rat L) (Set.range y) =
            IntermediateField.adjoin (Functional.Rat L) (Set.range (y ∘ rimInclusion)) ∧
          Algebra.trdeg (Functional.Rat L) (IntermediateField.adjoin (Functional.Rat L) (Set.range y)) =
            (boxSize N m : Cardinal) ∧
          RingHom.ker (aeval y).toRingHom = jetRows w b := by
  choose r hr using fun i : Grid N × Fin m => rhsInLocalization (h := h) hs i
  refine ⟨r,hr,?_⟩
  intro L field alg
  let _ : Algebra (Functional.Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let y := fun i => Functional.formalMap (K := K) (L := L) (jets N f m i)
  have ind : Function.Injective (functionEval (jets N f m ∘ rimInclusion)) :=
    functionIndependentReciprocal (reciprocalWithReleasedProvider S hs)
      (fun i => jetSolutions hs eq (rimInclusion i)) (boundaryClasses hs sn eq N m)
  have ai0 : AlgebraicIndependent K[X] (jets N f m ∘ rimInclusion) :=
    (algebraicIndependent_iff_injective_aeval).mpr ind
  have ai : AlgebraicIndependent (Functional.Rat L) (y ∘ rimInclusion) :=
    CoeffExtension.extendRational _ ai0
  refine ⟨ai,eliminateJetRows _ _ y ?_ ai⟩
  intro a d j
  change Functional.formalMap (K := K) (L := L) (jets N f m (a,j)) = _
  rw [jetRecurrence hs eq a d j,map_add,map_sum]
  have read := RingHom.congr_fun (Functional.mapsAgree (K := K) (L := L) embed) (r (a,j))
  change Functional.formalMap (K := K) (L := L) (Disc.series embed (r (a,j))) =
    CoeffExtension.rationalLaurent (Functional.regularMap (L := L) embed (r (a,j))) at read
  rw [hr] at read
  change Functional.formalMap (K := K) (L := L) (rhs h N m (a,j)) = _ at read
  change Functional.formalMap (K := K) (L := L) (rhs h N m (a,j)) + _ = _
  rw [read]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Algebra.smul_def,map_mul,formalScalar]
  rfl

end I4Base.SeedBox
