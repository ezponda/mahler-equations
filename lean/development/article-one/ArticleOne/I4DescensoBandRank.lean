import ArticleOne.I4DescensoBasis
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type}

theorem BasisSeed.same (a b : BasisSeed) :
    (a.g = b.g ∧ HEq a.i b.i ∧ a.k = b.k) ↔ a = b := by
  constructor
  · rcases a with @⟨g,ng,i,k⟩
    rcases b with @⟨f,nf,j,l⟩
    dsimp only
    rintro ⟨rfl,e,rfl⟩
    have := eq_of_heq e
    subst j
    rfl
  · rintro rfl; exact ⟨rfl,HEq.rfl,rfl⟩

namespace Data
variable (A : Data S I)
theorem none_iff (r : I) : A.columns.f r = 0 ↔ A.kind r = none := by
  cases h : A.kind r with
  | none => simp [columns,h]
  | some a => simp [columns,h,NeZero.ne a.g]

def bandRank (band : ℕ → Prop) : Prop :=
  ∀ z : I, Submodule.span ℚ ((fun Q (r : {r // A.kind r = A.kind z}) => A.c r.val Q) ''
    {q | band q}) = ⊤

variable [Fintype I]
theorem weights (z : I) (Q : ℕ) (r : I) :
    A.typed.weights z Q r = if A.kind r = A.kind z then A.c r Q else 0 := by
  unfold Typed.weights
  by_cases hz : A.columns.f z = 0
  · rw [dite_eq_left hz,(A.none_iff z).mp hz]
    by_cases hr : A.columns.f r = 0
    · rw [ite_eq_left hr]
      simp [columns,(A.none_iff r).mp hr]
    rw [ite_eq_right hr,ite_eq_right (mt (A.none_iff r).mpr hr)]
  rw [dite_eq_right hz]
  by_cases hr : A.columns.f r = 0
  · rw [dite_eq_left hr,(A.none_iff r).mp hr,A.kind_seed z hz]
    simp
  rw [dite_eq_right hr,A.kind_seed r hr,A.kind_seed z hz]
  simp only [RegularType.hit,typed,Fin.mk.injEq,BasisSeed.same,Option.some.injEq]

theorem rank (band : ℕ → Prop) (h : A.bandRank band) : A.typed.rank band := by
  intro z
  let J := {r // A.kind r = A.kind z}
  let B : (J → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun v r => if hr : A.kind r = A.kind z then v ⟨r,hr⟩ else 0
      map_add' := by intro x y; ext r; by_cases e : A.kind r = A.kind z <;> simp [e]
      map_smul' := by intro c x; ext r; by_cases e : A.kind r = A.kind z <;> simp [e] }
  have incl : ⊤ ≤ (Submodule.span ℚ (A.typed.weights z '' {q | band q})).comap B := by
    rw [← h z]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    apply Submodule.subset_span
    refine ⟨q,hq,?_⟩
    ext r
    rw [A.weights]
    by_cases e : A.kind r = A.kind z <;> simp [B,e]
  let v : J → ℚ := fun r => if r.val = z then 1 else 0
  have eq : Pi.single z (1:ℚ) = B v := by
    ext r
    by_cases e : r = z
    · subst r; simp [B,v]
    by_cases d : A.kind r = A.kind z <;> simp [B,v,e,d]
  rw [eq]
  exact incl (show v ∈ (⊤ : Submodule ℚ (J → ℚ)) from trivial)
end Data
end
end I4Descenso
