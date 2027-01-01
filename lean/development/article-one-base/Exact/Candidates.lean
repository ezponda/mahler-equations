import Exact.ShiftedRelation

/-! A rectangular family with distinct labelled exponents. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {ι : Type} {E : List ℤ} {L d H : ℕ}

def candidateTerm (a : ι →₀ ℕ) (j : ℕ) (z : ℤ) : MvPolynomial (Option ι) K :=
  rename some (monomial a (z:K)) * X none^j

theorem smallCell (a : ι →₀ ℕ) (j : ℕ) (z : ℤ) (hj : (j:ℤ) ∈ E)
    (hz : z.natAbs ≤ 2^L) (le : a.degree ≤ d) : SmallTerm E L d (candidateTerm a j z) := by
  induction a using Finsupp.induction₂ generalizing d with
  | zero =>
    change SmallTerm E L d (rename some (C (z:K)) * X none^j)
    rw [rename_C];exact .start _ _ _ hj hz
  | add_single i b a _ _ ih =>
    rw [map_add,Finsupp.degree_single] at le
    have start := ih (d:=d-b) (by omega)
    have step (n : ℕ) : SmallTerm E L (d-b+n) (candidateTerm a j z * X (some i)^n) := by
      induction n with
      | zero => simpa
      | succ n ht => rw [pow_succ,← mul_assoc];exact .step ht i
    have e := step b
    rw [Nat.sub_add_cancel (by omega : b ≤ d)] at e
    rw [candidateTerm,monomial_add_single,map_mul,map_pow,rename_X,mul_right_comm]
    exact e

variable [Fintype ι]
def centre (E : List ℤ) (j : Fin E.length) := (E.get j).toNat
abbrev Slots (ι : Type) (E : List ℤ) (d : ℕ) := Cube ι d × Fin E.length
def candidate (E : List ℤ) (c : Slots ι E d → ℤ) :=
  ∑ i, candidateTerm (expo i.1) (centre E i.2) (c i)

theorem centreExact (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (i : Fin E.length) :
    (centre E i : ℤ) = E.get i := Int.toNat_of_nonneg (range _ (E.get_mem i)).1

theorem candidateOffer (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H)
    (c : Slots ι E d → ℤ) (size : ∀ i, (c i).natAbs ≤ 2^L)
    {m : ℕ} (card : Fintype.card (Slots ι E d) ≤ 2^m) :
    Offer E L m (Fintype.card ι*d+1) (candidate E c) := by
  let e := Fintype.equivFin (Slots ι E d)
  let F (i : Slots ι E d) := candidateTerm (expo i.1) (centre E i.2) (c i)
  refine ⟨_,card,F ∘ e.symm,?_,Fintype.sum_equiv e F _ (by simp)⟩
  suffices ∀ i, SmallTerm E L (Fintype.card ι*d+1) (F i) from fun i => this _
  intro i
  apply smallCell _ _ _ _ (size i)
  · rw [Finsupp.degree_eq_sum]
    have h := Finset.sum_le_sum (s:=univ) (fun j _ => (show expo i.1 j ≤ d from (i.1 j).isLt.le))
    simpa using h.trans (Nat.le_succ _)
  · rw [centreExact range];exact E.get_mem _

def cellExp (E : List ℤ) (a : Slots ι E d) : Option ι →₀ ℕ :=
  Finsupp.mapDomain some (expo a.1) + Finsupp.single none (centre E a.2)

theorem cellInj (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) :
    Function.Injective (cellExp (ι:=ι) (d:=d) E) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have eq : a = b := by
    apply expoInj
    ext x
    have e := DFunLike.congr_fun h (some x)
    simpa [cellExp,Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)] using e
  subst b
  have e : centre E i = centre E j := by
    simp [cellExp] at h
    simpa using DFunLike.congr_fun h none
  have u := congrArg (fun t : ℕ => (t:ℤ)) e
  rw [centreExact range,centreExact range,nd.get_inj_iff] at u
  rw [u]

theorem candidateCoeff (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup)
    (c : Slots ι E d → ℤ) (i : Slots ι E d) :
    mvCoeff (cellExp E i) (candidate E c) = (c i:K) := by
  have h (j : Slots ι E d) : candidateTerm (expo j.1) (centre E j.2) (c j) =
      monomial (cellExp E j) (c j:K) := by rw [candidateTerm,rename_monomial,cellExp,monomial_add_single]
  rw [candidate,coeff_sum,sum_eq_single i]
  · rw [h];simp
  · intro j _ ne;rw [h,coeff_monomial,if_neg (fun e => ne (cellInj range nd e))]
  · simp

def collapsed (E : List ℤ) (α : K) (c : Slots ι E d → ℤ) (i : Cube ι d) : K :=
  ∑ j : Fin E.length, (c (i,j):K)*α^(centre E j)

theorem candidateImage (α : K) (v : ι → K) (c : Slots ι E d → ℤ) :
    bind₁ (specialInputs α v) (candidate E c) = translateBack v (boxPoly (collapsed E α c)) := by
  rw [candidate,map_sum,Fintype.sum_prod_type,boxPoly,map_sum]
  apply sum_congr rfl
  intro i _
  rw [collapsed,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [candidateTerm,map_mul,bind₁_rename,map_pow,bind₁_X_right,specialInputs,
    show specialInputs α v ∘ some = fun i => X i-C (v i) by rfl,translateBack,
    ← map_pow,mul_comm,← bind₁_C_right (fun i => X i-C (v i)) (α^centre E j),
    ← map_mul,C_mul_monomial,mul_comm]
end ArticleI
