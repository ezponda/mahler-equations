import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaOrderResult
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Submodule Matrix MvPowerSeries
open scoped Classical
variable {S : Alphabet} {F ι α : Type} [Field F] [Fintype ι] [Fintype α]

theorem squareRows [DecidableEq ι] (v : ι → α → F) (li : LinearIndependent F v) :
    ∃ a : ι → α, Function.Injective a ∧ (Matrix.of fun i j => v j (a i)).det ≠ 0 := by
  let A : Matrix α ι F := Matrix.of fun i j => v j i
  obtain ⟨κ,u,inj,eq,ind⟩ := exists_linearIndependent' F A.row
  letI := Fintype.ofInjective u inj
  have card : Fintype.card ι = Fintype.card κ := by
    calc
      _ = A.rank := by rw [rank_eq_finrank_span_cols]; exact (finrank_span_eq_card li).symm
      _ = _ := by rw [rank_eq_finrank_span_row,← eq]; exact finrank_span_eq_card ind
  let e := Fintype.equivOfCardEq card
  refine ⟨u ∘ e,inj.comp e.injective,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  exact ind.comp e e.injective

def band (S : Alphabet) (b : ℕ) : Finset (S →₀ ℕ) :=
  (Iic (Finsupp.equivFunOnFinite.symm (fun _ : S => 2*b))).filter fun a =>
    b < size a ∧ size a ≤ 2*b

theorem memBand {b : ℕ} (a : S →₀ ℕ) : a ∈ band S b ↔ b < size a ∧ size a ≤ 2*b := by
  rw [band,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  apply mem_Iic.mpr
  intro i
  exact (single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.2

def testcol (b : ℕ) (B : MvPowerSeries S F) : band S b → F :=
  fun i => coeff i.val B

theorem selectMinor (b : ℕ) (C : ι → MvPowerSeries S F) :
    ∃ (r : ℕ) (u : Fin r → ι) (a : Fin r → (S →₀ ℕ)),
      r ≤ Fintype.card ι ∧ Function.Injective u ∧ Function.Injective a ∧
      (∀ j, b < size (a j) ∧ size (a j) ≤ 2*b) ∧
      (minor (C ∘ u) a).det ≠ 0 ∧
      span F (Set.range (testcol b ∘ C ∘ u)) = span F (Set.range (testcol b ∘ C)) := by
  obtain ⟨κ,w,inj,eq,li⟩ := exists_linearIndependent' F (testcol b ∘ C)
  letI := Fintype.ofInjective w inj
  let e := (Fintype.equivFin κ).symm
  let u := w ∘ e
  obtain ⟨a,ia,nz⟩ := squareRows _ (li.comp e e.injective)
  refine ⟨_,u,fun i => (a i).val,Fintype.card_le_of_injective w inj,inj.comp e.injective,
    Subtype.val_injective.comp ia,fun i => (memBand _).mp (a i).property,nz,?_⟩
  change span F (Set.range (((testcol b ∘ C) ∘ w) ∘ e)) = _
  rw [e.surjective.range_comp,eq]
end I4Dispersa
