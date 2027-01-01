import ArticleOne.I4ContactoAngleFaceLocal
import ArticleOne.I4DescensoSpecialization
import Exact.Bridge
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section

variable {F I : Type} [NormedField F] [CompleteSpace F] [Fintype I]

omit [CompleteSpace F] [Fintype I] in
theorem absoluteValues51 {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F)
    (lt : ‖φ α‖ < 1) (i : I) :
    Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖) := by
  let a := Classical.choice (preparePrefix (sol i))
  obtain ⟨s,k,h⟩ := growthPrefixes hs a
  obtain ⟨u,l,g⟩ := growthTails (sol i) a
  let τ := prefixAt hs a 1 1
  have x := convergePlace φ lt (f:=τ) ⟨s,k,h 1 1 one_pos⟩
  have z := convergePlace φ lt (f:=f i-τ) ⟨u,l,g 1 1 one_pos⟩
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (z.add x)
  have e : placeTerm φ (φ α) (f i) n =
      placeTerm φ (φ α) (f i-τ) n+placeTerm φ (φ α) τ n := by
    simp [placeTerm,sub_mul]
  rw [e]
  exact norm_add_le _ _

omit [CompleteSpace F] in
theorem absoluteLinearValue {f : I → Series} {α : K} (φ : K →+* F)
    (ab : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖)) (c : I → K) :
    Summable (fun n => ‖I4Descenso.Specialization.term φ (∑ i, c i • f i) (φ α) n‖) := by
  let g (i : I) (n : ℕ) := ‖φ (c i)‖*‖placeTerm φ (φ α) (f i) n‖
  have total : Summable (fun n => ∑ i, g i n) :=
    summable_sum fun i _ => (ab i).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) total
  unfold I4Descenso.Specialization.term
  simp only [PowerSeries.smul_eq_C_mul,map_sum,PowerSeries.coeff_C_mul,map_mul,sum_mul]
  simpa only [g,placeTerm,← norm_mul,mul_assoc] using
    (norm_sum_le univ (fun i => (φ (c i)*φ (PowerSeries.coeff n (f i)))*(φ α)^n))

theorem classBasisSublist (f : I → Series) :
    ∃ B : Finset I, LinearIndependent K (fun i : ↥B => cl (f i.val)) ∧
      Submodule.span K (Set.range (fun i : ↥B => cl (f i.val))) =
        Submodule.span K (Set.range (cl ∘ f)) := by
  obtain ⟨J,a,inj,sp,li⟩ := exists_linearIndependent' K (cl ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  let B := univ.image a
  let g (j : J) : ↥B := ⟨a j,mem_image_of_mem _ (mem_univ _)⟩
  have gi : Function.Injective g := fun i j h => inj (congrArg (fun z : ↥B => z.val) h)
  have gs : Function.Surjective g := by
    intro x
    obtain ⟨i,_,e⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext e⟩
  let e := Equiv.ofBijective g ⟨gi,gs⟩
  refine ⟨B,?_,?_⟩
  · have eq : (cl ∘ f) ∘ a ∘ e.symm = fun i : ↥B => cl (f i.val) := by
      funext i
      change cl (f (g (e.symm i)).val) = _
      rw [show g (e.symm i) = i from e.apply_symm_apply i]
    exact eq ▸ li.comp e.symm e.symm.injective
  · have eq : Set.range (fun i : ↥B => cl (f i.val)) = Set.range ((cl ∘ f) ∘ a) := by
      ext z
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨j,rfl⟩ := gs i
        exact ⟨j,hi⟩
      · rintro ⟨j,hj⟩
        exact ⟨g j,hj⟩
    rw [eq,sp]

structure AffineClassBasis (f : I → Series) (α : K) (B : Finset I) where
  independent : LinearIndependent K (fun i : ↥B => cl (f i.val))
  coordinate : I → ↥B → K
  offset : I → K
  class_eq : ∀ i, ∑ j : ↥B, coordinate i j • cl (f j.val) = cl (f i)
  regular : ∀ i, RegularValue (∑ j, ArticleI.residual i (fun l : ↥B => l.val) (coordinate i) j • f j) α
    (offset i)

theorem chooseAffineBasis {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F)
    (lt : ‖φ α‖ < 1) : ∃ B : Finset I, Nonempty (AffineClassBasis f α B) := by
  obtain ⟨B,li,sp⟩ := classBasisSublist f
  have mem (i : I) : cl (f i) ∈ Submodule.span K (Set.range (fun j : ↥B => cl (f j.val))) := by
    rw [sp]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose c eq using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (mem i)
  have rat (i : I) : ∑ j, ArticleI.residual i (fun l : ↥B => l.val) (c i) j • f j ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    rw [map_sum]
    simp only [map_smul]
    rw [ArticleI.residualSum (fun j => cl (f j)) i _ (c i)]
    exact sub_eq_zero.mpr (eq i).symm
  have v (i : I) : HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (values51 φ α f i) :=
    hasValues51 hs sol φ lt i
  choose k h using fun i => I4Descenso.Specialization.regularAt φ (rat i)
    (I4Descenso.Specialization.linearSum φ v _)
    (absoluteLinearValue φ (absoluteValues51 hs sol φ lt) _)
  exact ⟨B,⟨li,c,k,eq,h⟩⟩
