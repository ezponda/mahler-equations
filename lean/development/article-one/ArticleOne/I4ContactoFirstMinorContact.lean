import ArticleOne.I4ContactoRotatedMinorEquations

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

variable {Y : Type} [Fintype Y] {p r : ℕ} {S : Alphabet} {y : Y → Series}
variable {f : Fin (r+1) → Series}

/-- Rotation followed by multiplication by any series preserves precision. -/
theorem rotationPreservesPrecision (g : Rot p) (U V : Series) (n : ℕ)
    (high : ∀ i < n, PowerSeries.coeff i V = 0) : U * rotate g V ∈ precision n := by
  apply Ideal.mul_mem_left
  apply Ideal.mem_span_singleton.mpr
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  change PowerSeries.coeff i (PowerSeries.rescale _ _) = 0
  rw [PowerSeries.coeff_rescale,high i hi,mul_zero]

theorem fixedFibreContact {d h L : ℕ} (f : Fin (r+1) → Series)
    (slow : ∀ h : ℕ, ∀ P : Form Y, P ≠ 0 → Degrees h d P →
      ∃ n ≤ L*(h+1), PowerSeries.coeff n (aeval (assign PowerSeries.X y) P) ≠ 0)
    (P : Form (Y ⊕ Fin (r+1))) (ne : P ≠ 0) (deg : Degrees h d P)
    (flat : ∀ v ∈ P.support, ∀ i, v (some (.inr i)) = 0) :
    ∃ n ≤ L*(h+1), PowerSeries.coeff n (aeval (assign PowerSeries.X (Sum.elim y f)) P) ≠ 0 := by
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr ne
  let j : Fin 1 := 0
  have z (u) (hu : u ∈ P.support) : (blockExp j ∘ privateExp) u = 0 := by
    funext i
    simp [blockExp,privateExp,flat u hu]
  have im : P.support.image (blockExp j ∘ privateExp) = {0} := by
    ext w
    rw [mem_image,mem_singleton]
    exact ⟨by rintro ⟨u,hu,rfl⟩; exact z u hu, by rintro rfl; exact ⟨v,hv,z v hv⟩⟩
  have nz := fibreNonzero hv j
  have zz : blockExp j (privateExp v) = 0 := z v hv
  rw [zz] at nz
  rw [← fibreSum y f P j,im,sum_singleton,show powers f (fun i => (0 : Blocks 1 r → ℕ) (j,i)) = 1
    by simp [powers],mul_one]
  exact slow h _ nz (fibreDegrees deg j 0)

theorem minorHeightBudget (A B C m h : ℕ) :
    (A+B)*(C*(h+m)+1) ≤ ((A+B)*(C*(m+1)+1))*(h+1) := by
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    C*(h+m)+1 ≤ C*((m+1)*(h+1))+1 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left C (by nlinarith)) _
    _ ≤ (C*(m+1)+1)*(h+1) := by
      rw [add_mul (C*(m+1)),mul_assoc,one_mul]
      exact Nat.add_le_add_left (Nat.le_add_left ..) _

set_option maxHeartbeats 1500000 in
/-- The first minor elimination of the proof of fixedorder for private
entries with denominators in the smaller alphabet. -/
theorem firstMinorContact (hp : p.Prime) (hs : PrimeSet S)
    (ord : OrderOfContact (S.erase p)) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (hf : ∀ i, SolutionOn (S.erase p) (f i)) (li : LinearIndependent K (mobile p ∘ f)) :
    contactList (Sum.elim y f) := by
  let a := Fintype.card Y
  let J := Blocks (a+1) r
  obtain ⟨g,_,lin⟩ := privateIndependent hp (smallerAlphabet hs p) hf li a
  let x : J → Series := privateRows g f
  have hx : contactList x := smallerContact ord (fun i => rotatedSolution hp (hf i.2) (g i.1)) lin
  intro d
  obtain ⟨m,U,_,rotateEq⟩ := rotatedMinorEquations g fix hy f d
  obtain ⟨C,eliminate⟩ := signedFirstDescentInPolynomialRing Y r (a*d+d)
  obtain ⟨L,slow⟩ := hy d
  obtain ⟨A,multiplier⟩ := hy C
  obtain ⟨B,privateEstimate⟩ := hx C
  let W := (A+B)*(C*(m+1)+1)
  refine ⟨max L W,?_⟩
  intro h P ne deg
  by_cases flat : ∀ v ∈ P.support, ∀ i, v (some (.inr i)) = 0
  · obtain ⟨i,hi,ci⟩ := fixedFibreContact f slow P ne deg flat
    exact ⟨i,hi.trans (Nat.mul_le_mul_right _ (le_max_left L W)),ci⟩
  push Not at flat
  obtain ⟨E,sys,ev⟩ := rotateEq h P deg flat
  obtain ⟨D,P',dNZ,pNZ,dDegree,pDegree,Q,identity⟩ := eliminate (h+m) E sys
  let φ : MinorRing Y J →ₐ[K] Series := aeval (assign PowerSeries.X (Sum.elim y x))
  let D₀ := aeval (assign (minorZ Y J) minorSlow) D
  let P₀ := aeval (assign (minorZ Y J) minorPrivate) P'
  have ideal : D₀*P₀ ∈ Ideal.span (Set.range E) := by
    change aeval (assign (minorZ Y J) minorSlow) D * aeval (assign (minorZ Y J) minorPrivate) P' ∈ _
    rw [identity]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))
  by_contra! contra
  let n := max L W*(h+1)+1
  have high (i : ℕ) (hi : i < n) :
      PowerSeries.coeff i (aeval (assign PowerSeries.X (Sum.elim y f)) P) = 0 :=
    contra i (Nat.le_of_lt_succ hi)
  have small (j : Fin (a+1)) : φ (E j) ∈ precision n := by
    change aeval (assign PowerSeries.X (Sum.elim y (privateRows g f))) (E j) ∈ precision n
    rw [ev]
    exact rotationPreservesPrecision _ _ _ n high
  obtain ⟨i,hi,ci⟩ := multiplier (C*(h+m)) D dNZ dDegree
  obtain ⟨j,hj,cj⟩ := privateEstimate (C*(h+m)) P' pNZ pDegree
  have ci' : PowerSeries.coeff i (φ D₀) ≠ 0 := by
    change PowerSeries.coeff i (aeval (assign PowerSeries.X (Sum.elim y x))
      (aeval (assign (minorZ Y J) minorSlow) D)) ≠ 0
    rwa [minorSlowEval]
  have cj' : PowerSeries.coeff j (φ P₀) ≠ 0 := by
    change PowerSeries.coeff j (aeval (assign PowerSeries.X (Sum.elim y x))
      (aeval (assign (minorZ Y J) minorPrivate) P')) ≠ 0
    rwa [minorPrivateEval]
  have impossible : n ≤ max L W*(h+1) := calc
    n ≤ i+j := precisionOfDescentIdeal φ E small ideal ci' cj'
    _ ≤ (A+B)*(C*(h+m)+1) := by rw [add_mul]; exact Nat.add_le_add hi hj
    _ ≤ W*(h+1) := minorHeightBudget A B C m h
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right L W)
  exact (Nat.not_succ_le_self _) impossible

end
end I4Contacto
