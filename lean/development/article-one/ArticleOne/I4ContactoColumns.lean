import ArticleOne.I4ContactoDetected
open ArticleI Polynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
abbrev Col (A : ι → L → MvPolynomial S K) := (i : ι) × (j : L) × ↥(A i j).support
variable (A : ι → L → MvPolynomial S K)
def lab (z : Col A) := z.2.1.val
def dil (z : Col A) := index S z.2.2.val
def scalar (i : ι) (z : Col A) := if i=z.1 then (A z.1 z.2.1).coeff z.2.2.val else 0
lemma columns (i : ι) : expression S L (A i) =
    ∑ z : Col A, scalar A i z • V (dil A z) (basisSeed (lab A z)) := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · rw [Fintype.sum_sigma,expression]
    apply Finset.sum_congr rfl
    intro j _
    unfold applyOp
    simp only [scalar,ite_true,dil,lab]
    exact (Finset.sum_coe_sort _ _).symm
  · intro j _ ne
    simp [scalar,Ne.symm ne]
  · simp

variable {p : ℕ}
def epiece (g : Rot p) (a : Option Label) (d : ℕ) (c : K) : K[X] :=
  if a = none then C (c*((rootVal p g)^d-1))*X^d else 0

def pair (g : Rot p) (a : Label) (d : ℕ) (hd : 0 < d) (c : K) (v : Bool) : Term p :=
  ⟨a,d,hd,if v then g else 1,if v then c else -c⟩

lemma pieces (g : Rot p) (a : Option Label) (d : ℕ) (hd : 0 < d) (c : K) :
    increment (c • V d (basisSeed a)) g = (epiece g a d c : Series) +
      ∑ b : ↥a.toFinset, ∑ v : Bool, (pair g b.val d hd c v).ps := by
  rw [Finset.sum_coe_sort a.toFinset (fun b => ∑ v : Bool, (pair g b d hd c v).ps)]
  cases a with
  | none =>
    simp only [increment,map_smul,basisSeed,seedSequence,impulseSeed,Vexpand hd.ne',
      PowerSeries.expand_X]
    have eq : rotate g (PowerSeries.X^d) =
        PowerSeries.C ((rootVal p g)^d) * PowerSeries.X^d := by
      change PowerSeries.rescale (rootVal p g) _ = _
      rw [map_pow,PowerSeries.rescale_X,mul_pow,map_pow]
    rw [eq]
    simp [epiece,PowerSeries.smul_eq_C_mul]
    ring
  | some a =>
    simp only [Fintype.sum_bool,pair,Term.ps,ite_true,Bool.false_eq_true,ite_false,rotateOne]
    simp [increment,epiece,map_smul,sub_eq_add_neg]
abbrev Slot := (z : Col A) × (_ : ↥(lab A z).toFinset) × Bool
def polys (g : Rot p) (i : ι) := ∑ z : Col A, epiece g (lab A z) (dil A z) (scalar A i z)
def terms (hs : PrimeSet S) (g : Rot p) (i : ι) (t : Slot A) :=
  pair g t.2.1.val (dil A t.1) (indexPos hs _) (scalar A i t.1) t.2.2
lemma expressInc (hs : PrimeSet S) (g : Rot p) (i : ι) :
    increment (expression S L (A i)) g = (polys A g i : Series) + ∑ t, (terms A hs g i t).ps := by
  have t := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K))
    (show polys A g i = ∑ z : Col A, epiece g (lab A z) (dil A z) (scalar A i z) from rfl)
  rw [map_sum] at t
  change (polys A g i : Series) = _ at t
  rw [columns A i,t,Fintype.sum_sigma (fun t : Slot A => (terms A hs g i t).ps),← Finset.sum_add_distrib,increment,map_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_sigma]
  exact pieces g (lab A z) (dil A z) (indexPos hs _) _

lemma polySource (g : Rot p) (i : ι) (d : ℕ) (nz : (polys A g i).coeff d ≠ 0) :
    ∃ z : Col A, lab A z = none ∧ dil A z = d := by
  rw [polys,finsetSum_coeff] at nz
  obtain ⟨z,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  unfold epiece at e
  split at e
  next h =>
    rw [coeff_C_mul_X_pow] at e
    exact ⟨z,h,(by by_contra v; simp [Ne.symm v] at e)⟩
  next => simp at e
