import WindowRawTerm
import WindowAssignmentCosts
import WindowIsolation

/-! Apply the interior and exterior Taylor bounds to the original
occurrence labels of a retained summand. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}

def windowSmallPositions (S : Alphabet) {I : Type} [Fintype I] (G : ℕ)
    (a : I → S →₀ ℕ) (δ mesh : ℝ) : Finset (WindowBoxTag S G I) :=
  (windowBoxPositions S G a δ mesh).filter isSmallWindowBox

variable {P : WindowBoxTag S G I → Polynomial ℤ}
variable {d : CappedOuter e p (windowBoxPositions S G a δ mesh)
    (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P}
variable {n : ℕ} (term : RetainedTerm d n)

/-- An actual retained interior occurrence pays the smaller Taylor
cost. Its index is read from the same labelled fibre used in the
cancellation proof. -/
theorem RetainedTerm.interiorIndexBound
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (large : 1 < L)
    (δp : 0 < δ) (cp : 0 < C₁) (many : 2 ≤ S.card)
    (i : d.inside) (smooth : (seedAt e p i.val).conductor.primeFactors ⊆ S)
    (dilateSmooth : (dilateAt e p i.val).primeFactors ⊆ S) :
    ∃ t : ℕ, 0 < t ∧ term.seedDegree i.val = t*dilateAt e p i.val ∧
      PowerSeries.coeff t (seedAt e p i.val).series ≠ 0 ∧
      (t:ℝ) ≤ (((seedAt e p i.val).conductor:ℝ)*(P (d.cover i)).natDegree)*
        C₁*L^((S.card:ℝ)*δ) := by
  obtain ⟨t,tp,degree,coeff⟩ := term.seedIndex i.val
  let k := d.cover i
  let j : (windowBoxPositions S G a δ mesh) := ⟨k,(d.valid i).1⟩
  let s := dilateAt e p i.val
  let f := (seedAt e p i.val).conductor
  have sp : 0 < s := Nat.mul_pos ((e i.val.val.1).smoothPositive (chooseTag e p i.val))
    ((e i.val.val.1).initialPositive (chooseTag e p i.val))
  have fp : 0 < f := (seedAt e p i.val).conductor_pos
  have support : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset smooth dilateSmooth
  have ratio := cover.interiorRatioOfChoice large δp cp many (f*s) (Nat.mul_pos fp sp)
    support k (d.valid i).1 (fun c hc div => d.least i _ (by
      simp only [mem_inter,windowSmallPositions,mem_filter,isSmallWindowBox]
      exact ⟨hc,hc,trivial⟩) div)
  have leaf : some i ∈ d.fibreLabels k := by simp [CappedOuter.fibreLabels,k]
  have subt : term.seedDegree i.val ≤ term.outer (.inl k) := by
    rw [term.seedDegreeInside i]
    exact (single_le_sum (fun j _ => Nat.zero_le _) leaf).trans_eq
      (mem_finsuppAntidiag.mp (term.localDegree j)).1
  have bound : t*s ≤ windowBoxSize S a L δ mesh k*(P k).natDegree := by
    rw [← degree]
    exact subt.trans (term.cap k (d.valid i).1)
  exact ⟨t,tp,degree,coeff,windowInteriorTaylorBound sp rfl bound ratio⟩

/-- An actual exterior regular occurrence pays the larger Taylor
cost. The term's full degree controls its individual component. -/
theorem RetainedTerm.exteriorIndexBound
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (large : 1 < L)
    (ρ C : ℝ) (i : copies m) (outside : i ∉ d.inside)
    (regular : seedAt e p i ≠ .impulse)
    (smooth : (seedAt e p i).conductor.primeFactors ⊆ S)
    (dilateSmooth : (dilateAt e p i).primeFactors ⊆ S)
    (output : (n:ℝ) ≤ C*L^(1+ρ)) :
    ∃ t : ℕ, 0 < t ∧ term.seedDegree i = t*dilateAt e p i ∧
      PowerSeries.coeff t (seedAt e p i).series ≠ 0 ∧
      (t:ℝ) ≤ (((seedAt e p i).conductor:ℝ)*C)*L^(ρ+δ) := by
  obtain ⟨t,tp,degree,coeff⟩ := term.seedIndex i
  let s := dilateAt e p i
  let f := (seedAt e p i).conductor
  have sp : 0 < s := Nat.mul_pos ((e i.val.1).smoothPositive (chooseTag e p i))
    ((e i.val.1).initialPositive (chooseTag e p i))
  have fp : 0 < f := (seedAt e p i).conductor_pos
  have support : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset smooth dilateSmooth
  have exterior (k) (hk) : ¬ f*s ∣ windowBoxSize S a L δ mesh k :=
    fun div => outside ((d.read i).mpr ⟨regular,k,hk,div⟩)
  have le : t*s ≤ n := by
    rw [← degree]
    exact ((single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)).trans_eq term.totalDegree
  have range : ((t*s:ℕ):ℝ) ≤ C*L^(1+ρ) := (by exact_mod_cast le : ((t*s:ℕ):ℝ) ≤ n).trans output
  exact ⟨t,tp,degree,coeff,cover.exteriorTaylorBound large ρ C f s t fp sp support exterior range⟩

end ArticleI.Manuscript.WindowRawArrays
