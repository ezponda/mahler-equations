import Exact.Entropy
import Exact.Offer

/-! Rectangular coefficient arrays and injective encoding. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical Pointwise
variable {ι : Type} {s : Constants} {d n m u : ℕ} {P Q : MvPolynomial ι K}

def Within (d : ℕ) (P : MvPolynomial ι K) :=
  ∀ a ∈ P.support, ∀ i, a i < d

def Prices (s : Constants) (n : ℕ) (P : MvPolynomial ι K) :=
  ∀ a, Weight s n (mvCoeff a P)

theorem withinRaise (p : Within d P) (h : d ≤ u) : Within u P :=
  fun i hi j => lt_of_lt_of_le (p i hi j) h

theorem withinAdd (p : Within d P) (q : Within d Q) : Within d (P+Q) :=
  fun i hi => (mem_union.mp (support_add hi)).elim (p i) (q i)

theorem withinMul (p : Within (u+1) P) (q : Within d Q) : Within (d+u) (P*Q) := by
  intro i hi j
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul P Q hi)
  have := p _ ha j
  have := q _ hb j
  rw [Finsupp.add_apply];omega

theorem withinConst (x : K) : Within 1 (C x : MvPolynomial ι K) := by
  intro a ha i
  by_cases z : x = 0 <;> simp [support_C,z] at ha
  simp [ha]

theorem withinX (i : ι) : Within 2 (X i : MvPolynomial ι K) := by
  intro a ha j
  rw [support_X,mem_singleton] at ha
  by_cases e : i = j <;> simp [ha,e]

theorem pricesRaise (p : Prices s n P) (le : n ≤ m) : Prices s m P :=
  fun a => .raise (p a) le

theorem pricesAdd (p : Prices s n P) (q : Prices s n Q) : Prices s (n+1) (P+Q) := by
  intro i
  rw [MvPolynomial.coeff_add];exact weightAdd (p _) (q _)

theorem pricesScale {x : K} (h : Weight s m x) (p : Prices s n P) :
    Prices s (m+n) (C x * P) := by
  intro i
  rw [coeff_C_mul];exact .mul h (p _)

variable [Fintype ι]
abbrev Cube (ι : Type) (d : ℕ) := ι → Fin d

def expo (a : Cube ι d) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem expoAt (a : Cube ι d) (i : ι) : expo a i = (a i).val := rfl

theorem expoInj : Function.Injective (expo (ι:=ι) (d:=d)) := by
  intro a b h
  exact funext fun i => Fin.ext (DFunLike.congr_fun h i)

theorem expoCover (p : Within d P) {a} (h : a ∈ P.support) :
    ∃ b : Cube ι d, expo b = a := ⟨fun i => ⟨a i,p a h i⟩,by ext; rfl⟩

theorem boxExt (p : Within d P) (q : Within d Q)
    (e : ∀ a : Cube ι d, mvCoeff (expo a) P = mvCoeff (expo a) Q) : P = Q := by
  apply MvPolynomial.ext
  intro a
  by_cases h : a ∈ P.support
  · obtain ⟨b,rfl⟩ := expoCover p h;exact e b
  by_cases k : a ∈ Q.support
  · obtain ⟨b,rfl⟩ := expoCover q k;exact e b
  simp [notMem_support_iff.mp h,notMem_support_iff.mp k]

def boxPoly (a : Cube ι d → K) : MvPolynomial ι K :=
  ∑ i, monomial (expo i) (a i)

theorem boxCoeff (a : Cube ι d → K) (i : Cube ι d) :
    mvCoeff (expo i) (boxPoly a) = a i := by
  rw [boxPoly,coeff_sum,sum_eq_single i]
  · simp
  · intro j _ ne;rw [coeff_monomial,if_neg (fun h => ne (expoInj h))]
  · simp

theorem boxWithin (a : Cube ι d → K) : Within d (boxPoly a) := by
  intro i hi j
  have e := mem_support_iff.mp hi
  rw [boxPoly,coeff_sum] at e
  obtain ⟨b,_,nz⟩ := exists_ne_zero_of_sum_ne_zero e
  by_cases he : expo b = i
  · rw [← he,expoAt];exact (b j).isLt
  simp [coeff_monomial,he] at nz

theorem boxPrices {a : Cube ι d → K} (h : ∀ i, Weight s n (a i)) :
    Prices s n (boxPoly a) := by
  intro i
  by_cases hi : i ∈ (boxPoly a).support
  · obtain ⟨b,rfl⟩ := expoCover (boxWithin a) hi
    rw [boxCoeff];exact h _
  rw [notMem_support_iff.mp hi];exact .zero _

theorem pricesBoxMul (h : Prices s m P) {a : Cube ι d → K}
    (g : ∀ i, Weight s n (a i)) :
    Prices s (m+n+Fintype.card (Cube ι d)) (P * boxPoly a) := by
  intro i
  rw [mul_comm,boxPoly,Finset.sum_mul,coeff_sum]
  apply Weight.sum
  · rw [card_univ];exact Nat.lt_two_pow_self.le
  intro b _
  rw [coeff_monomial_mul']
  split
  · rw [mul_comm];exact .mul (h _) (g b)
  · exact .zero _
end ArticleI
