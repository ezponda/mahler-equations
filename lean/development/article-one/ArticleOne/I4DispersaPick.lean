import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaSelect
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli MvPowerSeries Submodule
open scoped Classical
variable {S : Alphabet} {F ι : Type} [Field F] [Fintype ι] {m b : ℕ}

structure Pick (B : ι → MvPowerSeries S F) (m b : ℕ) where
  R : ℕ
  src : Fin R → ι
  res : Fin R → ZMod m
  row : Fin R → (S →₀ ℕ)
  distinct : Function.Injective fun j => (src j,res j)
  rowInj : Function.Injective row
  rangeRow : ∀ j, b < size (row j) ∧ size (row j) ≤ 2*b
  count : R ≤ Fintype.card ι * period m ^ S.card
  det : (minor (sections m res (B ∘ src)) row).det ≠ 0
  J : ι → Fin R → F
  matchRows : ∀ i, ∑ j, J i j • testcol b (sections m res (B ∘ src) j) = testcol b (B i)

theorem pick (B : ι → MvPowerSeries S F) (b : ℕ) (g : Residues S m) :
    Nonempty (Pick B m b) := by
  obtain ⟨T,card,all⟩ := g
  let C (x : ι × T) := part (fun a => (index S a : ZMod m)) x.2.val (B x.1)
  obtain ⟨R,u,a,le,inj,ai,banded,nz,sp⟩ := selectMinor b C
  have gen (i : ι) : testcol b (B i) ∈ span F (Set.range (testcol b ∘ C ∘ u)) := by
    rw [sp]
    have eq : testcol b (B i) = ∑ r : T, testcol b (C (i,r)) := by
      funext t
      let r : T := ⟨index S t.val,all _⟩
      rw [Finset.sum_apply,sum_eq_single r]
      · change _ = if (index S t.val : ZMod m) = r.val then coeff t.val (B i) else 0
        rw [if_pos rfl]
        rfl
      · intro s _ ne
        change (if (index S t.val : ZMod m) = s.val then coeff t.val (B i) else 0) = 0
        exact if_neg (fun e => ne (Subtype.ext e.symm))
      · simp
    rw [eq]
    exact Submodule.sum_mem _ (fun r _ => subset_span ⟨(i,r),rfl⟩)
  choose J hj using fun i => (mem_span_range_iff_exists_fun F).mp (gen i)
  have bd : R ≤ Fintype.card ι * period m ^ S.card := by
    rw [Fintype.card_prod,Fintype.card_coe] at le
    exact le.trans (Nat.mul_le_mul_left _ card)
  refine ⟨⟨R,fun j => (u j).1,fun j => (u j).2.val,a,?_,ai,banded,bd,nz,J,hj⟩⟩
  intro i j e
  exact inj (Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2))
end I4Dispersa
