import Lattices.Split
/-! All homogeneous K-relations of the block tables generate the value
ideal after extension to E. The reduction uses the sublist argument
from ArticleI.Bridge, with arbitrary E and no rational-series quotient. -/
noncomputable section
namespace Lattice
open ArticleI ShortB MvPolynomial
open scoped Classical
variable {ι κ E : Type} [Field E] [Algebra E ℂ]

theorem kernelViaSublist (I : Ideal (MvPolynomial ι E)) (y : ι → ℂ) (a : κ → ι)
    (indep : AlgebraicIndependent E (y ∘ a))
    (kills : I ≤ RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] ℂ).toRingHom)
    (reduce : ∀ i, ∃ q : MvPolynomial κ E, X i - rename a q ∈ I) :
    RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] ℂ).toRingHom = I := by
  choose q hq using reduce
  let m := Ideal.Quotient.mkₐ E I
  have E : m = (m.comp (rename a)).comp (aeval q) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (hq i)
  apply le_antisymm _ kills
  intro p hp
  have e : p - rename a (aeval q p) ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun E p)
  have he := RingHom.mem_ker.mp (kills e)
  change aeval y (p - rename a (aeval q p)) = (0 : ℂ) at he
  have ep : aeval y p = (0 : ℂ) := RingHom.mem_ker.mp hp
  rw [map_sub,ep,aeval_rename,zero_sub,neg_eq_zero] at he
  have zero := (algebraicIndependent_iff_injective_aeval.mp indep) (he.trans (map_zero _).symm)
  simpa only [zero,map_zero,sub_zero] using e


variable [Fintype ι] [Fintype κ]
variable {M : Type} [AddCommGroup M] [Module K M] {v : ι → M} {y : ι → ℂ}

def relations (E : Type) [Field E] [Algebra K E] (v : ι → M) : Set (MvPolynomial ι E) :=
  {P | ∃ c : ι → K, (∑ i, c i • v i) = 0 ∧ P = ∑ i, C (algebraMap K E (c i)) * X i}

variable [Algebra K E] [IsScalarTower K E ℂ]

omit [Algebra E ℂ] [IsScalarTower K E ℂ] in
lemma reduce (a : κ → ι) (span : Submodule.span K (Set.range (v ∘ a)) =
    Submodule.span K (Set.range v)) (i : ι) :
    ∃ q : MvPolynomial κ E, X i - rename a q ∈ Ideal.span (relations E v) := by
  have mem : v i ∈ Submodule.span K (Set.range (v ∘ a)) := by
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  let q : MvPolynomial κ E := ∑ l, C (algebraMap K E (c l)) * X l
  refine ⟨q,Ideal.subset_span ⟨residual i a c,?_,?_⟩⟩
  · rw [residualSum]
    exact sub_eq_zero.mpr hc.symm
  · have eq := residualSum (fun j => (X j : MvPolynomial ι E)) i a c
    simp only [Algebra.smul_def,IsScalarTower.algebraMap_apply K E (MvPolynomial ι E),
      algebraMap_eq] at eq
    simpa only [q,map_sum,map_mul,rename_C,rename_X] using eq.symm

omit [IsScalarTower K E ℂ] in
lemma fields (kills : Ideal.span (relations E v) ≤
    RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] ℂ).toRingHom) (a : κ → ι)
    (span : Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v)) :
    IntermediateField.adjoin E (Set.range y) = IntermediateField.adjoin E (Set.range (y ∘ a)) := by
  let F := IntermediateField.adjoin E (Set.range (y ∘ a))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := reduce (E := E) a span i
    have e := RingHom.mem_ker.mp (kills hq)
    change aeval y (X i - rename a q) = (0 : ℂ) at e
    rw [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
    change y i ∈ F
    rw [e]
    let t : κ → F := fun l => ⟨y (a l),IntermediateField.subset_adjoin E _ ⟨l,rfl⟩⟩
    have eq : F.val.comp (aeval t) = (aeval (y ∘ a) : MvPolynomial κ E →ₐ[E] ℂ) := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    rw [← eq]
    exact (aeval t q).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨a j,rfl⟩


theorem eliminate (killed : ∀ c : ι → K, (∑ i, c i • v i) = 0 →
    ∑ i, embed (c i) * y i = 0)
    (ind : ∀ (J : Type) [Fintype J] (a : J → ι), LinearIndependent K (v ∘ a) →
       AlgebraicIndependent E (y ∘ a)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) = (rank v : Cardinal) ∧
    RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] ℂ).toRingHom =
      Ideal.span (relations E v) := by
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K v
  let : Fintype J := Fintype.ofInjective a inj
  have ai := ind J a li
  have kills : Ideal.span (relations E v) ≤
      RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] ℂ).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,h,rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval y (∑ i, C (algebraMap K E (c i)) * X i) = (0:ℂ)
    simp only [map_sum,map_mul,aeval_C,aeval_X,← IsScalarTower.algebraMap_apply]
    exact killed c h
  constructor
  · rw [fields kills a span,independentDegree ai,rank,← span,finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai kills (reduce a span)

omit [Algebra E ℂ] [IsScalarTower K E ℂ] in
theorem extend_columns {I : ι → Set ℕ} {n : ι → ℕ}
    (li : LinearIndependent K (fun i => column K (I i) (n i))) :
    LinearIndependent E (fun i => column E (I i) (n i)) := by
  have map (i : ι) (d : ℕ) :
      algebraMap K E (column K (I i) (n i) d) = column E (I i) (n i) d := by
    simp [column,weights,chi,apply_ite]
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have each (f : E →ₗ[K] K) : f (c i) = 0 := by
    apply Fintype.linearIndependent_iff.mp li (f ∘ c) _ i
    funext d
    have e := congrFun h d
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,← map] at e
    have eq (j : ι) : c j * algebraMap K E (column K (I j) (n j) d) =
        column K (I j) (n j) d • c j := by rw [Algebra.smul_def,mul_comm]
    simp only [eq] at e
    have he := congrArg f e
    simp only [map_sum,map_zero,map_smul,smul_eq_mul] at he
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Function.comp_apply,mul_comm] using he
  let b := Module.Basis.ofVectorSpace K E
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext (fun j => each (b.coord j))

lemma eval_kills (I : ι → Set ℕ) (n : ι → ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (c : ι → K) (h : (∑ i, c i • column K (I i) (n i)) = 0) :
    ∑ i, embed (c i) * vals I n z i = 0 := by
  have total := hasSum_sum (s := Finset.univ)
    (f := fun i j => embed (c i) * ShortB.term (I i) (n i) z j)
    (a := fun i => embed (c i) * vals I n z i)
    (fun i _ => (summable_term (I i) (n i) hz).hasSum.mul_left (embed (c i)))
  have eq : (fun j => ∑ i, embed (c i) * ShortB.term (I i) (n i) z j) = fun _ => 0 := by
    funext j
    have he := congrArg embed (congrFun h j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,
      map_mul,map_zero,embed,map_column] at he
    simp only [ShortB.term,embed]
    rw [show (∑ i, algebraMap K ℂ (c i) * (z^j * column ℂ (I i) (n i) j)) =
        z^j * ∑ i, algebraMap K ℂ (c i) * column ℂ (I i) (n i) j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,he,mul_zero]
  rw [eq] at total
  exact total.unique hasSum_zero

lemma pack_independent {N : Type} [AddCommGroup N] [Module K N] {w : ι → N}
    (h : ∀ c : ι → K, (∑ i, c i • w i) = 0 → (∑ i, c i • v i) = 0)
    (a : κ → ι) (li : LinearIndependent K (v ∘ a)) : LinearIndependent K (w ∘ a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : ι → K := fun i => ∑ j, if a j = i then c j else 0
  have eq {A : Type} [AddCommGroup A] [Module K A] (u : ι → A) :
      ∑ i, d i • u i = ∑ j, c j • (u ∘ a) j := by
    simp only [d,Finset.sum_smul,ite_smul,zero_smul]
    rw [Finset.sum_comm]
    simp
  apply Fintype.linearIndependent_iff.mp li c
  rw [← eq v]
  exact h d (by rw [eq w,hc])
end Lattice
