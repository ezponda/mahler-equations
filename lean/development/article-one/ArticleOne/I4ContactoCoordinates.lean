import ArticleOne.I4ContactoBox
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {E : List ℤ} {N d m n a b : ℕ}

def latticeMap (B : Fin n → MvPolynomial I K) : (Fin n → ℤ) →+ MvPolynomial I K where
  toFun c := ∑ i, (c i:K) • B i
  map_zero' := by simp
  map_add' := by intro x y; simp [add_smul,sum_add_distrib]

lemma latticeDigit (B : Fin m → MvPolynomial I K) (z : Fin m → Fin (b+1)) :
    latticePoly B z = latticeMap B (boxVec m b z) := by
  simp [latticeMap,latticePoly,boxVec]

def coordVec (U : Fin N → Fin n → ℤ) (V : Fin m → Fin n → ℤ) (z : Boxes N m a b) :=
  (∑ i, (z.1 i).val • U i) - (∑ i, (z.2 i).val • V i)

lemma coordBound (U : Fin N → Fin n → ℤ) (V : Fin m → Fin n → ℤ)
    {A B : ℕ} (h : ∀ i j, |U i j| ≤ (A:ℤ)) (k : ∀ i j, |V i j| ≤ (B:ℤ))
    (z : Boxes N m a b) (j : Fin n) :
    |coordVec U V z j| ≤ ((N*a*A+m*b*B:ℕ):ℤ) := by
  have one {l r C : ℕ} (P : Fin l → Fin n → ℤ) (c : Fin l → Fin (r+1))
      (t : ∀ i j, |P i j| ≤ (C:ℤ)) :
      |(∑ i, (c i).val • P i) j| ≤ ((l*r*C:ℕ):ℤ) := by
    rw [Finset.sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    have e (i : Fin l) : |((c i).val • P i) j| ≤ (r:ℤ)*C := by
      rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (c i).val)]
      exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (c i).isLt) (t i j)
        (abs_nonneg _) (by positivity)
    simpa [mul_assoc] using sum_le_sum (s:=univ) (fun i _ => e i)
  rw [coordVec,Pi.sub_apply,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (one U z.1 h) (one V z.2 k))

lemma digitDecomp {T : Type} [AddCommGroup T] (A : (Fin N → ℤ) →+ T)
    (z : Fin N → Fin (a+1)) :
    A (boxVec N a z) = ∑ i, (z i).val • A (Pi.single i 1) := by
  simp only [← map_nsmul,← map_sum]
  apply congrArg A
  funext j
  simp [Finset.sum_apply,Pi.single_apply,boxVec]

theorem coordFaithful (ψ : (Fin N → ℤ) →+ MvPolynomial I K)
    (R : MvPolynomial I K) (B : Fin m → MvPolynomial I K)
    (T : Fin n → MvPolynomial I K) (U : Fin N → Fin n → ℤ) (V : Fin m → Fin n → ℤ)
    (u : ∀ i, ψ (Pi.single i 1) = latticeMap T (U i))
    (v : ∀ i, R * B i = latticeMap T (V i))
    (z : Boxes N m a b) :
    diffImage ψ R (latticePoly B) z = latticeMap T (coordVec U V z) := by
  rw [diffImage,digitDecomp,coordVec,map_sub,map_sum,map_sum]
  simp only [map_nsmul,← u,← v]
  congr 1
  rw [latticePoly,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_smul_eq_nsmul,mul_smul_comm]
