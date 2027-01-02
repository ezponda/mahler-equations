import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoStrictHouse
import ArticleOne.I4ContactoAffineField
import ArticleOne.I4ContactoAffineRank
import ArticleOne.I4DescensoEv
open ArticleI ArticleI.Manuscript Real Finset Filter NumberField MvPolynomial
open scoped Classical
namespace I4Contacto.Effective
noncomputable section

def StrictLocalBound {F I : Type} [NormedField F] [Fintype I]
    (φ : K →+* F) (f : I → Series) (α : K) : Prop :=
  I4Descenso.Specialization.RankAndIdeal φ f α (values51 φ α f) ∧ ∀ u : ℕ,
    ∃ C h₀ : ℝ, 0 < C ∧ ∀ P : MvPolynomial I ℤ,
      MvPolynomial.map (Int.castRingHom K) P ∉ Ideal.span (generators f α) →
      P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C*height51 P)) ≤ ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖

theorem PackingSupply.restrict {I I' ι : Type} [Fintype ι] {S : Alphabet}
    {f : I → Series} (a : ∀ i, Data S (f i)) (j : I' → I)
    {d J : ℕ} (h : PackingSupply a ι d J) : PackingSupply (fun i => a (j i)) ι d J := by
  filter_upwards [h] with M hm
  obtain ⟨D,pos,div,sep⟩ := hm
  exact ⟨D,pos,fun t ⟨i,hi⟩ => div t ⟨j i,hi⟩,sep⟩

private theorem shiftedLinearBound {C j W h V : ℝ} (pC : 0 < C) (pW : 1 ≤ W)
    (hj : j ≤ h) (hh : 1 ≤ h) (bound : exp (-(C*(h+j))) ≤ W*V) :
    exp (-((2*C+log W)*h)) ≤ V := by
  have t := mul_le_mul_of_nonneg_left (show h+j ≤ 2*h by linarith) pC.le
  have w := mul_le_mul_of_nonneg_left hh (log_nonneg pW)
  have e : log W-(2*C+log W)*h ≤ -(C*(h+j)) := by nlinarith
  have b := exp_le_exp.mpr e
  rw [sub_eq_add_neg,exp_add,exp_log (by linarith)] at b
  exact le_of_mul_le_mul_left (b.trans bound) (by linarith)

set_option maxHeartbeats 1500000 in
theorem packingLocalDependent {F I ι : Type} [NormedField F] [CompleteSpace F]
    [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Data S (f i)) (pack : ∀ d J, PackingSupply a ι d J) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → StrictLocalBound φ f α := by
  obtain ⟨B,⟨A⟩⟩ := chooseAffineBasis hs sol φ lt
  let g : ↥B → Series := fun j => f j.val
  let aB : ∀ j, Data S (g j) := fun j => a j.val
  have li : LinearIndependent K (cl ∘ g) := A.independent
  obtain ⟨s,h⟩ := packingLocalHouse hs (fun j : ↥B => sol j.val) li φ nz lt aB
    (fun d J => (pack d J).restrict a Subtype.val)
  refine ⟨insert α (s ∪ A.constants),?_⟩
  intro L field contains η kind ext
  have fieldTransfer : (s : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_left _ hx))
  have fieldAffine : (A.constants : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_right _ hx))
  have value := hasValues51 hs sol φ lt
  have absolute := absoluteValues51 hs sol φ lt
  have independent := basisIndependentOfHouse φ (values51 φ α g) L (by
    intro u
    obtain ⟨C,h₀,_,bound⟩ := h L fieldTransfer η kind ext u
    refine ⟨h₀,fun P r nz deg above house z => ?_⟩
    have e := bound P r nz deg above house
    rw [z,norm_zero] at e
    exact (not_le_of_gt (exp_pos _)) e)
  refine ⟨A.evaluatedRankAndIdeal φ (values51 φ α f) value absolute independent,?_⟩
  intro u
  obtain ⟨C,h₀,pC,bound⟩ := h L fieldTransfer η kind ext u
  obtain ⟨D,W,pD,pW,house⟩ := A.integralHouse L fieldAffine u
  let V := max 1 ‖(D:F)‖
  have pV : 1 ≤ V := le_max_left _ _
  refine ⟨2*C+log V,max h₀ (max 1 (log W)),by linarith [log_nonneg pV],?_⟩
  intro P out degree large
  let P₀ := MvPolynomial.map (Int.castRingHom K) P
  let Q := MvPolynomial.C (D:K)*A.substitute P₀
  have nzD : (D:K) ≠ 0 := by exact_mod_cast pD.ne'
  have nzQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr nzD) (A.substitute_ne_zero out)
  have degreeQ : Q.totalDegree ≤ u := by
    have d := totalDegree_mul (MvPolynomial.C (D:K)) (A.substitute P₀)
    rw [totalDegree_C,zero_add] at d
    exact d.trans ((A.substituteDegree P₀).trans (AffineClassBasis.mappedIntegerDegree P |>.trans degree))
  have houseQ : IntegralHouse L Q (exp (height51 P+log W)) := by
    rw [exp_add,exp_log (by linarith),mul_comm]
    exact house P degree
  have above : h₀ ≤ height51 P+log W :=
    ((le_max_left _ _).trans large).trans (le_add_of_nonneg_right (log_nonneg pW))
  have z := bound Q _ nzQ degreeQ above houseQ
  have ev := A.evaluatedSubstitute φ (values51 φ α f) value absolute P₀
  change eval₂Hom φ (values51 φ α g) (A.substitute P₀) = _ at ev
  change _ ≤ ‖eval₂Hom φ (values51 φ α g) (MvPolynomial.C (D:K)*A.substitute P₀)‖ at z
  rw [map_mul,eval₂Hom_C,map_natCast,ev,norm_mul] at z
  have eq : eval₂Hom φ (values51 φ α f) P₀ =
      eval₂Hom (Int.castRingHom F) (values51 φ α f) P := by
    rw [show P₀ = MvPolynomial.map (Int.castRingHom K) P from rfl,eval₂Hom_map_hom,
      show φ.comp (Int.castRingHom K) = Int.castRingHom F from Subsingleton.elim _ _]
  rw [eq] at z
  have h₁ := (le_max_left 1 (log W)).trans ((le_max_right h₀ _).trans large)
  have hj := (le_max_right 1 (log W)).trans ((le_max_right h₀ _).trans large)
  exact shiftedLinearBound pC pV hj h₁
    (z.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem strictLocalDependent [ExternalInput.Evertse] {F I ι : Type} [NormedField F] [CompleteSpace F]
    [Fintype I] [Fintype ι] {S : Alphabet} {α : K} {b : ι → S → ℝ} (a : Family S I)
    (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, mass (b i) ≤ 1)
    (strict : ∑ i, (1-mass (b i)) < 1) (cov : LimitCover (operatorSupport a) b)
    (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → StrictLocalBound φ a.series α :=
  packingLocalDependent a.primes (solutions a) φ nz lt (rows a)
    (strictSupply a I4Descenso.arithmetic pb le strict cov)

theorem strictLocalEmpty {F I : Type} [NormedField F] [CompleteSpace F] [Fintype I] [IsEmpty I]
    {f : I → Series} {α : K} (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → StrictLocalBound φ f α := by
  let S : Alphabet := ∅
  have hs : PrimeSet S := by simp [S,PrimeSet]
  let a : ∀ i, Data S (f i) := isEmptyElim
  refine packingLocalDependent (ι:=Fin 0) hs isEmptyElim φ nz lt a (fun d J => ?_)
  exact Eventually.of_forall fun _ =>
    ⟨isEmptyElim,isEmptyElim,fun _ ⟨i,_⟩ => isEmptyElim i,by simp [NoShort,value]⟩
