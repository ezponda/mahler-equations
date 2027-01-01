import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaShiftW
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
namespace Boxes
abbrev Mon (R d : ℕ) := {e : Fin R →₀ ℕ // e.degree ≤ d}

def slack (R d : ℕ) : Mon R d ≃ {e : Option (Fin R) →₀ ℕ // e.degree = d} where
  toFun e := ⟨Finsupp.equivFunOnFinite.symm (fun i => i.elim (d-e.val.degree) e.val), by
    have := e.property
    simp [Finsupp.degree_eq_sum,Fintype.sum_option] at *
    omega⟩
  invFun e := ⟨Finsupp.equivFunOnFinite.symm (fun i => e.val (some i)), by
    have := e.property
    simp [Finsupp.degree_eq_sum,Fintype.sum_option] at *
    omega⟩
  left_inv e := by ext i; simp
  right_inv e := by
    ext i
    have := e.property
    cases i <;> simp [Finsupp.degree_eq_sum,Fintype.sum_option] at * <;> omega

def stars (R d : ℕ) : Mon R d ≃ Sym (Option (Fin R)) d :=
  (slack R d).trans (Sym.equivNatSum _ _).symm

instance (R d : ℕ) : Fintype (Mon R d) := Fintype.ofEquiv _ (stars R d).symm

def M (R d : ℕ) := (d+R).choose R

theorem cardMon (R d : ℕ) : Fintype.card (Mon R d) = M R d := by
  rw [Fintype.card_congr (stars R d), Sym.card_sym_eq_choose,Fintype.card_option,
    Fintype.card_fin,show R+1+d-1=d+R by omega,← Nat.choose_symm (by omega : d ≤ d+R)]
  simp [M]

abbrev Idx (R d H m : ℕ) := Mon R d × Fin (H/m)
variable {R d H m : ℕ} [NeZero m]
def expo (i : Idx R d H m) := i.1.val
def time (r : Fin R → ZMod m) (i : Idx R d H m) :=
  (-∑ j, (expo i j : ZMod m)*r j).val + m*i.2.val

theorem admissible (r : Fin R → ZMod m) (i : Idx R d H m) :
    time r i ≤ H ∧ (expo i).degree ≤ d ∧
    (time r i : ZMod m) + ∑ j, (expo i j : ZMod m)*r j = 0 := by
  refine ⟨?_,i.1.property,?_⟩
  · have a := Nat.mul_le_mul_left m (show i.2.val+1 ≤ H/m from i.2.isLt)
    rw [Nat.mul_add,mul_one] at a
    unfold time
    have := ZMod.val_lt (-∑ j, (expo i j : ZMod m)*r j)
    have := Nat.mul_div_le H m
    omega
  · simp [time]

theorem inject (r : Fin R → ZMod m) :
    Function.Injective (fun i : Idx R d H m => (time r i,expo i)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  obtain ⟨et,ex⟩ := Prod.mk.inj e
  have : x = y := Subtype.ext ex
  subst y
  simp only [time,expo,add_right_inj] at et
  exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) et))
theorem shifts (h : m ≤ H) : H ≤ 2*m*(H/m) := by
  have a : 1 ≤ H/m := (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (by simpa)
  have b := Nat.mod_lt H (NeZero.pos m)
  have c := Nat.mod_add_div H m
  nlinarith
theorem cardIdx (R d H m : ℕ) : Fintype.card (Idx R d H m) = M R d*(H/m) := by
  rw [Fintype.card_prod,cardMon,Fintype.card_fin]
end Boxes
end I4Dispersa
