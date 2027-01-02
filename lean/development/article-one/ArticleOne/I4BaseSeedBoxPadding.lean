import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseSeedBoxJets

noncomputable section
namespace I4Base.SeedBox
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S U : Alphabet} {N : S → ℕ} {h : Option Label} {f : Series}

def extendedWeight (S U : Alphabet) (k : ℕ) (p : U) : K :=
  if p.val ∈ S then (p.val : K)^k else 0

def extendedLengths (N : S → ℕ) (U : Alphabet) (p : U) : ℕ :=
  if e : p.val ∈ S then N ⟨p.val,e⟩ else 1

theorem widenJetDen (sub : S ⊆ U) (k : ℕ) :
    widen sub (jetDen S k) = den U (extendedWeight S U k) := by
  simp only [den,widen,map_add,map_one,map_sum,map_mul,rename_C,rename_X]
  congr 1
  apply Fintype.sum_of_injective (includePrime sub)
  · intro p q eq
    exact Subtype.ext (congrArg (fun t : U => t.val) eq)
  · intro p hp
    have out : p.val ∉ S := fun e => hp ⟨⟨p.val,e⟩,rfl⟩
    simp [extendedWeight,out]
  · intro p
    simp [extendedWeight,jetWeight,includePrime,p.property]

def pad (sub : S ⊆ U) (a : Grid N) : Grid (extendedLengths N U) :=
  ⟨a.val.mapDomain (includePrime sub),by
    intro p
    have inj : Function.Injective (includePrime sub) := fun _ _ e =>
      Subtype.ext (congrArg (fun t : U => t.val) e)
    by_cases hp : p.val ∈ S
    · let q : S := ⟨p.val,hp⟩
      have ep : includePrime sub q = p := Subtype.ext rfl
      rw [← ep,Finsupp.mapDomain_apply_of_injective inj]
      simpa [extendedLengths,includePrime,q,hp] using a.property q
    · have out : p ∉ Set.range (includePrime sub) :=
        fun ⟨q,e⟩ => hp (show p.val ∈ S from (congrArg (fun t : U => t.val) e) ▸ q.property)
      rw [Finsupp.mapDomain_of_notMem_range a.val p out]
      simp [extendedLengths,hp]⟩

theorem padIndex (sub : S ⊆ U) (a : Grid N) : index U (pad sub a).val = index S a.val := by
  have prod (T : Alphabet) (b : T →₀ ℕ) : index T b = b.prod (fun p n => p.val^n) := by
    unfold index Finsupp.prod
    symm
    rw [← Finset.prod_subset (Finset.subset_univ b.support)]
    intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]
  rw [prod,prod]
  change ((a.val.mapDomain (includePrime sub)).prod (fun p n => p.val^n)) = _
  exact Finsupp.prod_mapDomain_index_inj (h := fun (p : U) (n : ℕ) => p.val^n)
    (fun p q e => Subtype.ext (congrArg (fun t : U => t.val) e))

theorem paddedActiveBoundary (sub : S ⊆ U) (a : Grid N) :
    (∃ p : S, (pad sub a).val (includePrime sub p) + 1 =
      extendedLengths N U (includePrime sub p)) ↔ Outer a := by
  have inj : Function.Injective (includePrime sub) := fun _ _ e =>
    Subtype.ext (congrArg (fun t : U => t.val) e)
  unfold Outer
  apply exists_congr
  intro p
  change a.val.mapDomain (includePrime sub) (includePrime sub p) + 1 = _ ↔ _
  rw [Finsupp.mapDomain_apply_of_injective inj]
  simp [extendedLengths,includePrime,p.property]

theorem equationOfWidened (hs : PrimeSet S) (hu : PrimeSet U) (sub : S ⊆ U)
    (hz : PowerSeries.constantCoeff f = 0)
    (eq : applyOp U (den U (extendedWeight S U 0)) f = basisSeed h) :
    Equation (S := S) h f := by
  rw [← widenJetDen sub 0,widenAction hs hu sub _ hz,denAction hs _ hz] at eq
  refine ⟨hz,?_⟩
  simpa only [jetWeight,pow_zero,one_smul] using (sub_eq_iff_eq_add.mp eq)

/-- Two active primes suffice even when the equation is presented in a
larger alphabet that accommodates the conductor. -/
theorem ordinaryAtPairFromWidened [ExternalInput.Evertse] (hs : PrimeSet S) (hu : PrimeSet U) (sub : S ⊆ U)
    (sn : S.Nonempty) (two : S.card ≤ 2) (hz : PowerSeries.constantCoeff f = 0)
    (eq : applyOp U (den U (extendedWeight S U 0)) f = basisSeed h)
    (N : S → ℕ) (m : ℕ) {x : K} (ha : InDisc x) :
    AlgebraicIndependent K (ordinary N f x ∘ rimInclusion (m := m)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinary (m := m) N f x))) =
        (boxSize N m : Cardinal) ∧
      ∃ (b : Grid N × Fin m → K)
        (E : MvPolynomial (Grid N × Fin m) K ≃ₐ[K] MvPolynomial (Grid N × Fin m) K),
        (∀ i, HasSum (term (rhs h N m i) (embed x)) (embed (b i))) ∧
        RingHom.ker (aeval (ordinary N f x) : MvPolynomial (Grid N × Fin m) K →ₐ[K] ℂ).toRingHom =
          Ideal.comap E.toAlgHom.toRingHom (jetRows (fun j => jetWeight S j.val) b) := by
  obtain ⟨ai,_,rank,ideal⟩ :=
    ordinaryAt hs sn (equationOfWidened hs hu sub hz eq) N m ha (Or.inr (Or.inl two))
  exact ⟨ai,rank,ideal⟩

end I4Base.SeedBox
