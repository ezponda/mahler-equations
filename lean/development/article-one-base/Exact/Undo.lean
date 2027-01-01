import Exact.Degrees

/-! A reverse translation in the fraction field certifies formal
nonvanishing before evaluating any of the tuple functions. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {ι : Type}
abbrev FormField (ι : Type) := FractionRing (Form ι)

def intoField (ι : Type) : Form ι →ₐ[K] FormField ι :=
  IsScalarTower.toAlgHom _ _ _

def undo (D : Polynomial K) (N : ι → Polynomial K) : Form ι →ₐ[K] FormField ι :=
  aeval fun
    | none => intoField ι (X none)
    | some i => intoField ι (X (some i)) + intoField ι (inZ ι (N i))/intoField ι (inZ ι D)

theorem undoInZ (D : Polynomial K) (N : ι → Polynomial K) (p : Polynomial K) :
    undo D N (inZ ι p) = intoField ι (inZ ι p) := by
  have eq : (undo D N).comp (inZ ι) = (intoField ι).comp (inZ ι) := by
    apply Polynomial.algHom_ext
    simp [inZ,undo]
  exact DFunLike.congr_fun eq p

theorem intoFieldInjective : Function.Injective (intoField ι) :=
  IsFractionRing.injective _ _

theorem intoFieldUnit {D : Polynomial K} (hd : D.eval 0 ≠ 0) :
    intoField ι (inZ ι D) ≠ 0 := by
  intro h
  have e : inZ ι D = 0 := intoFieldInjective (h.trans (map_zero _).symm)
  have u := seriesInZ (fun _ : ι => 0) (fun _ => 0) D
  rw [e,map_zero,eq_comm,Polynomial.coe_eq_zero_iff] at u
  exact hd (by rw [u,Polynomial.eval_zero])

def translatedX (D : Polynomial K) (N : ι → Polynomial K) (i : ι) : Form ι :=
  inZ ι D * X (some i) + inZ ι (-N i)

theorem undoX {D : Polynomial K} (N : ι → Polynomial K) (hd : D.eval 0 ≠ 0) (i : ι) :
    undo D N (translatedX D N i) = intoField ι (inZ ι D * X (some i)) := by
  rw [translatedX,map_add,map_mul,undoInZ,undoInZ,map_mul,undo,aeval_X,map_neg,map_neg,
    mul_add,mul_div_cancel₀ _ (intoFieldUnit hd),add_neg_cancel_right]

theorem translatedDegrees {D : Polynomial K} {N : ι → Polynomial K} {m : ℕ}
    (hd : D.natDegree ≤ m) (hn : ∀ i, (N i).natDegree ≤ m) (i : ι) :
    Degrees m 1 (translatedX D N i) := by
  apply degreesAdd
  · exact degreesRaise (degreesMul (degreesInZ D) (degreesVariable i)) (by omega) (by omega)
  · exact degreesRaise (degreesInZ (-N i)) (by simpa using hn i) (by omega)
end ArticleI
