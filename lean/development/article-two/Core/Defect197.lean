import Core.Return196
import Mathlib.LinearAlgebra.Dimension.RankNullity
noncomputable section
namespace II197
open Cardinal Module LinearMap Finsupp
open scoped Classical
variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem defect_comp (f g : V →ₗ[K] V) :
    Module.rank K (ker (g.comp f)) ≤ Module.rank K (ker g) + Module.rank K (ker f) := by
  let S := ker (g.comp f)
  let t := f.comp S.subtype
  have H : range t ≤ ker g := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let u := (S.subtype.comp (ker t).subtype).codRestrict (ker f) (fun x => x.property)
  have hu : Function.Injective u := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : ker f => y.val) h))
  exact t.rank_range_add_rank_ker.ge.trans (add_le_add (Submodule.rank_mono H) (u.rank_le_of_injective hu))

theorem remove (v : I → V) :
    ∃ S : Set I, LinearIndepOn K v S ∧ #(↥(Sᶜ : Set I)) ≤ Module.rank K (ker (linearCombination K v)) := by
  obtain ⟨S,hS,h⟩ := exists_maximal_linearIndepOn K v
  refine ⟨S,hS,?_⟩
  let T := ↥(Sᶜ : Set I)
  let D := ker (linearCombination K v)
  have choose (i : T) : ∃ z : D, z.val i.val ≠ 0 ∧ ∀ j : T, j ≠ i → z.val j.val = 0 := by
    obtain ⟨a,ha,mem⟩ := h i.val i.property
    obtain ⟨l,hl,e⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp mem
    have H (j : T) : l j.val = 0 := Finsupp.notMem_support_iff.mp (fun hh => j.property (hl hh))
    refine ⟨⟨Finsupp.single i.val a - l,?_⟩,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,linearCombination_single,e,sub_self]
    · simp [H i,ha]
    · intro j ne
      simp [H j,Finsupp.single_apply,show i.val ≠ j.val from fun he => ne (Subtype.ext he.symm)]
  choose z diag off using choose
  have li : LinearIndependent K z := by
    let L : D →ₗ[K] (I → K) := LinearMap.pi fun i => (Finsupp.lapply i).comp D.subtype
    apply LinearIndependent.of_comp L
    exact II105.independentOfPivot (fun i j => (z i).val j) (fun _ => (0:ℕ))
      (fun i => i.val) diag (fun i j ne nz => (nz (off j i ne.symm)).elim)
  exact li.cardinal_le_rank
end II197
