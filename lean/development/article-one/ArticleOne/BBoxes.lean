import ArticleOne.BJoint
import ArticleOne.BRows
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {T : Type} {k d H B e : ℕ}

abbrev Box (k d H B : ℕ) := Fin (H+1) × Mon k d → Fin B

def encode (x : Box k d H B) := pol (fun p => ((x p).val : K))

theorem encode_inj : Function.Injective (encode (k := k) (d := d) (H := H) (B := B)) := by
  intro x y h
  funext p
  apply Fin.ext
  apply Nat.cast_injective (R := K)
  exact (read_pol (fun q => ((x q).val : K)) p).symm.trans
    ((congrArg (fun P : MvPolynomial (Fin k) (Polynomial K) =>
      (P.coeff (expVec p.2)).coeff p.1.val) h).trans (read_pol _ p))

def coord (w : Fin e → K) (x : Fin e → Fin B) : K := ∑ i, ((x i).val : K) * w i

theorem coord_inj (w : Fin e → K) (li : LinearIndependent ℚ w) :
    Function.Injective (coord (B := B) w) := by
  intro x y eq
  have E : ∑ i, (((x i).val : ℚ) - (y i).val) • w i = 0 := by
    simp only [sub_smul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  funext i
  exact Fin.ext (Nat.cast_injective (R := ℚ) (sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp li _ E i)))

abbrev CoBox (k d H e B : ℕ) := Fin (H+1) × Mon k d → Fin e → Fin B

def encodeCo (w : Fin e → K) (x : CoBox k d H e B) := pol (fun p => coord w (x p))

theorem encodeCo_inj (w : Fin e → K) (li : LinearIndependent ℚ w) :
    Function.Injective (encodeCo (k := k) (d := d) (H := H) (B := B) w) := by
  intro x y h
  funext p
  apply coord_inj w li
  exact (read_pol (fun q => coord w (x q)) p).symm.trans
    ((congrArg (fun P : MvPolynomial (Fin k) (Polynomial K) =>
      (P.coeff (expVec p.2)).coeff p.1.val) h).trans (read_pol _ p))

abbrev Inputs (k d H B e u : ℕ) (m C : T → ℕ) :=
  Box k d H B × ((t : T) → CoBox k (d-u) (m t - 1) e (C t))

theorem input_card [Fintype T] (u : ℕ) (m C : T → ℕ) (hm : ∀ t, 0 < m t) :
    Fintype.card (Inputs k d H B e u m C) =
      B^((H+1)*(d+k).choose k) * ∏ t, (C t)^(e*(m t*(d-u+k).choose k)) := by
  simp only [Inputs,Box,CoBox,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi,
    Fintype.card_fin,mon_card,← pow_mul,Nat.sub_add_cancel (hm _)]
end I6B
