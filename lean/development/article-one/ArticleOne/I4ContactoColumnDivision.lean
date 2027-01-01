import ArticleOne.I4ContactoLeadingRemainders

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

abbrev PrivatePolynomial (Y X : Type) := MvPolynomial X (Form Y)

def privateMonomial {Y X : Type} (v : X →₀ ℕ) : PrivatePolynomial Y X :=
  monomial v 1

/-- Coefficient degrees and allowed private exponents of a polynomial column. -/
def ColumnBounds {Y X : Type} (h d : ℕ) (allowed : (X →₀ ℕ) → Prop)
    (P : PrivatePolynomial Y X) : Prop :=
  (∀ v, Degrees h d (P.coeff v)) ∧ ∀ v ∈ P.support, allowed v

namespace ColumnBounds

variable {Y X : Type} {h d h' d' : ℕ} {p : (X →₀ ℕ) → Prop}
variable {P Q : PrivatePolynomial Y X}

theorem zero : ColumnBounds h d p (0 : PrivatePolynomial Y X) := by
  simp [ColumnBounds,Degrees]

theorem sub (a : ColumnBounds h d p P) (b : ColumnBounds h d p Q) :
    ColumnBounds h d p (P-Q) := by
  refine ⟨?_,?_⟩
  · intro v
    rw [coeff_sub]
    have neg : Degrees h d (-(Q.coeff v)) := by
      intro u hu
      have nz := mem_support_iff.mp hu
      rw [coeff_neg] at nz
      exact b.1 v u (mem_support_iff.mpr (neg_ne_zero.mp nz))
    simpa only [sub_eq_add_neg] using degreesAdd (a.1 v) neg
  · intro v hv
    exact (mem_union.mp (support_sub X P Q hv)).elim (a.2 v) (b.2 v)

theorem sum {I : Type} (s : Finset I) (F : I → PrivatePolynomial Y X)
    (a : ∀ i ∈ s, ColumnBounds h d p (F i)) : ColumnBounds h d p (∑ i ∈ s, F i) := by
  refine ⟨fun v => ?_,?_⟩
  · rw [coeff_sum]
    exact degreesSum s _ (fun i hi => (a i hi).1 v)
  · intro v hv
    by_contra no
    apply mem_support_iff.mp hv
    rw [coeff_sum]
    apply sum_eq_zero
    intro i hi
    apply notMem_support_iff.mp
    exact fun mem => no ((a i hi).2 v mem)

theorem scale {c : Form Y} (hc : Degrees h' d' c) (a : ColumnBounds h d p P) :
    ColumnBounds (h'+h) (d'+d) p (C c * P) := by
  refine ⟨fun v => ?_,?_⟩
  · rw [coeff_C_mul]
    exact degreesMul hc (a.1 v)
  · intro v hv
    apply a.2 v
    by_contra! no
    exact mem_support_iff.mp hv (by rw [coeff_C_mul,notMem_support_iff.mp no,mul_zero])

theorem monomial {c : Form Y} {v : X →₀ ℕ} (hc : Degrees h d c) (hv : p v) :
    ColumnBounds h d p (monomial v c) := by
  constructor
  · intro u
    rw [coeff_monomial]
    split
    · exact hc
    · simp [Degrees]
  · intro u hu
    have e : v = u := by
      by_contra no
      exact mem_support_iff.mp hu (by rw [coeff_monomial,ite_eq_right (fun e => (no e).elim)])
    simpa [← e] using hv

theorem scaleMonomial {c : Form Y} {v : X →₀ ℕ} (hc : Degrees h d c) (hv : p v) :
    ColumnBounds h d p (C c * privateMonomial v) := by
  rw [privateMonomial,C_mul_monomial,mul_one]
  exact monomial hc hv

end ColumnBounds

/-- A row of monomial division with its leading term separated. The private
measure is additive. The hypotheses on tails are verified by grlex below. -/
structure DivisionRow (Y X : Type) (h d : ℕ) (weight : (X →₀ ℕ) →+ ℕ) where
  lead : X →₀ ℕ
  leadingCoeff : Form Y
  tail : Finset (X →₀ ℕ)
  coeff : (X →₀ ℕ) → Form Y
  nonzero : leadingCoeff ≠ 0
  positive : 0 < weight lead
  leadingBound : Degrees h d leadingCoeff
  coeffBound : ∀ v ∈ tail, Degrees h d (coeff v)
  weightDrop : ∀ v ∈ tail, weight v < weight lead
  totalDrop : ∀ v ∈ tail, v.degree ≤ lead.degree

def DivisionRow.polynomial {Y X : Type} {h d : ℕ} {weight : (X →₀ ℕ) →+ ℕ}
    (row : DivisionRow Y X h d weight) : PrivatePolynomial Y X :=
  C row.leadingCoeff * privateMonomial row.lead +
    ∑ v ∈ row.tail, C (row.coeff v) * privateMonomial v

private theorem privateMonomial_mul {Y X : Type} (u v : X →₀ ℕ) :
    (privateMonomial u : PrivatePolynomial Y X) * privateMonomial v = privateMonomial (u+v) := by
  simp only [privateMonomial,monomial_mul_monomial,one_mul]

private theorem columnCoeffProduct {Y : Type} {k h d : ℕ} (f : Fin k → Form Y)
    (cap : ∀ i, Degrees h d (f i)) :
    Degrees (k*h) (k*d) (∏ i, f i) := by
  simpa only [card_univ,Fintype.card_fin] using degreeProd univ f cap

private theorem columnCoeffReplace {Y : Type} {k h d : ℕ} (f : Fin k → Form Y)
    (cap : ∀ i, Degrees h d (f i)) (i : Fin k) :
    ∀ c : Form Y, Degrees h d c → Degrees (k*h) (k*d) ((∏ j ∈ univ.erase i, f j)*c) := by
  intro c hc
  have t := degreeProd (univ.erase i) f cap
  have size : (univ.erase i : Finset (Fin k)).card + 1 = k := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have := i.isLt
    omega
  have eh : (univ.erase i : Finset (Fin k)).card*h+h = k*h := by
    simpa only [Nat.add_mul,one_mul] using congrArg (·*h) size
  have ed : (univ.erase i : Finset (Fin k)).card*d+d = k*d := by
    simpa only [Nat.add_mul,one_mul] using congrArg (·*d) size
  simpa only [eh,ed] using degreesMul t hc

private theorem divisionRowStep {Y X : Type} {h d : ℕ} {weight : (X →₀ ℕ) →+ ℕ}
    (row : DivisionRow Y X h d weight) (c : Form Y) (q : X →₀ ℕ) :
    C (c*row.leadingCoeff) * privateMonomial (q+row.lead) =
      (C c * privateMonomial q) * row.polynomial -
        ∑ v ∈ row.tail, C (c*row.coeff v) * privateMonomial (q+v) := by
  have term (v : X →₀ ℕ) (a : Form Y) :
      (C c * privateMonomial q) * (C a * privateMonomial v) =
        C (c*a) * privateMonomial (q+v) := by
    rw [map_mul,← privateMonomial_mul]
    ac_rfl
  rw [DivisionRow.polynomial,mul_add,Finset.mul_sum,term]
  simp only [term]
  abel

private theorem splitSubtraction {A : Type} [AddCommGroup A] (x y z : A) :
    x-(y+z) = (0-y)+(x-z) := by abel

set_option maxHeartbeats 3500000 in
/-- Each column is divided with a common power determined by its allowed
weight. The identity and coefficient bounds hold in the free ring. -/
theorem dividePrivateColumn {Y X : Type} {k h d ℓ : ℕ} {weight : (X →₀ ℕ) →+ ℕ}
    (rows : Fin k → DivisionRow Y X h d weight) (n : ℕ) {u : X →₀ ℕ}
    (cap : u.degree ≤ ℓ) (mass : weight u ≤ n) :
    let a := ∏ j, (rows j).leadingCoeff
    ∃ (R : PrivatePolynomial Y X) (Q : Fin k → PrivatePolynomial Y X),
      C (a^n) * privateMonomial u = R + ∑ j, Q j * (rows j).polynomial ∧
      ColumnBounds ((k*h)*n) ((k*d)*n) (fun v => v.degree ≤ ℓ ∧
        avoidsLeading (fun j => (rows j).lead) v) R ∧
      ∀ j, ColumnBounds ((k*h)*n) ((k*d)*n) (fun v => v.degree ≤ ℓ) (Q j) := by
  let f (i : Fin k) := (rows i).leadingCoeff
  let a := ∏ i, f i
  have adeg : Degrees (k*h) (k*d) a := columnCoeffProduct f (fun i => (rows i).leadingBound)
  have terminal (b : ℕ) (u : X →₀ ℕ) (cap : u.degree ≤ ℓ)
      (standard : avoidsLeading (fun j => (rows j).lead) u) :
      ∃ (R : PrivatePolynomial Y X) (Q : Fin k → PrivatePolynomial Y X),
        C (a^b) * privateMonomial u = R + ∑ j, Q j * (rows j).polynomial ∧
        ColumnBounds ((k*h)*b) ((k*d)*b) (fun v => v.degree ≤ ℓ ∧
          avoidsLeading (fun j => (rows j).lead) v) R ∧
        ∀ j, ColumnBounds ((k*h)*b) ((k*d)*b) (fun v => v.degree ≤ ℓ) (Q j) :=
    ⟨_,fun _ => 0,by simp,ColumnBounds.scaleMonomial (degreesPow adeg b) ⟨cap,standard⟩,
      fun _ => ColumnBounds.zero⟩
  induction n generalizing u with
  | zero =>
    apply terminal 0 u cap
    intro i le
    change (rows i).lead ≤ u at le
    obtain ⟨q,eq⟩ := exists_add_of_le le
    rw [eq,map_add] at mass
    have := (rows i).positive
    omega
  | succ n ih =>
    by_cases standard : avoidsLeading (fun j => (rows j).lead) u
    · exact terminal (n+1) u cap standard
    obtain ⟨i,le⟩ := not_forall.mp standard
    have leadLe : (rows i).lead ≤ u := not_not.mp le
    obtain ⟨q,eq⟩ := exists_add_of_le leadLe
    have uq : q+(rows i).lead = u := by rw [eq,add_comm]
    let c := ∏ j ∈ univ.erase i, f j
    have ca : c*f i = a := prod_erase_mul _ _ (mem_univ i)
    let t := (rows i).tail
    let F (v : X →₀ ℕ) := c*(rows i).coeff v
    have cdeg : Degrees (k*h) (k*d) c := by
      simpa only [mul_one] using columnCoeffReplace f (fun i => (rows i).leadingBound) i 1
        (by simpa only [map_one] using (degreesConst (ι:=Y) (h:=h) (d:=d) 1))
    have fdeg {v : X →₀ ℕ} (hv : v ∈ t) : Degrees (k*h) (k*d) (F v) :=
      columnCoeffReplace f (fun i => (rows i).leadingBound) i _ ((rows i).coeffBound v hv)
    have smaller (v : X →₀ ℕ) (hv : v ∈ t) : (q+v).degree ≤ ℓ ∧ weight (q+v) ≤ n := by
      have drop := (rows i).totalDrop v hv
      have lower := (rows i).weightDrop v hv
      rw [← uq,map_add] at cap mass
      rw [map_add,map_add]
      exact ⟨by omega,by omega⟩
    choose! R Q identity rDegree qDegree using fun v hv =>
      ih (smaller v hv).1 (smaller v hv).2
    let remainder : PrivatePolynomial Y X := 0 - ∑ v ∈ t, C (F v) * R v
    let quotient (j : Fin k) : PrivatePolynomial Y X :=
      (if j=i then C (a^n*c) * privateMonomial q else 0) - ∑ v ∈ t, C (F v) * Q v j
    have sumBounds {p : (X →₀ ℕ) → Prop} (G : (X →₀ ℕ) → PrivatePolynomial Y X)
        (bound : ∀ v ∈ t, ColumnBounds ((k*h)*n) ((k*d)*n) p (G v)) :
        ColumnBounds ((k*h)*(n+1)) ((k*d)*(n+1)) p (∑ v ∈ t, C (F v) * G v) := by
      apply ColumnBounds.sum
      intro v hv
      simpa only [Nat.mul_succ, Nat.add_comm] using ColumnBounds.scale (fdeg hv) (bound v hv)
    have main : ColumnBounds ((k*h)*(n+1)) ((k*d)*(n+1)) (fun v => v.degree ≤ ℓ)
        (C (a^n*c) * privateMonomial q) := by
      rw [← uq,map_add] at cap
      apply ColumnBounds.scaleMonomial _ (Nat.le_trans (Nat.le_add_right ..) cap)
      simpa only [Nat.mul_succ] using degreesMul (degreesPow adeg n) cdeg
    refine ⟨remainder,quotient,?_,ColumnBounds.sub ColumnBounds.zero (sumBounds R rDegree),?_⟩
    · have step := divisionRowStep (rows i) c q
      change C (c*f i) * privateMonomial (q+(rows i).lead) =
        C c * privateMonomial q * (rows i).polynomial -
          ∑ v ∈ t, C (F v) * privateMonomial (q+v) at step
      rw [ca,uq] at step
      have tails : (∑ v ∈ t, C (F v) * (C (a^n) * privateMonomial (q+v))) =
          (∑ v ∈ t, C (F v) * R v) +
            ∑ j, (∑ v ∈ t, C (F v) * Q v j) * (rows j).polynomial := by
        calc
          _ = ∑ v ∈ t, (C (F v) * R v + ∑ j, C (F v) * Q v j * (rows j).polynomial) := by
            apply sum_congr rfl
            intro v hv
            rw [identity v hv,mul_add,Finset.mul_sum]
            simp only [mul_assoc]
          _ = _ := by
            rw [sum_add_distrib]
            congr 1
            rw [sum_comm]
            simp only [sum_mul]
      have leading : (∑ j, (if j=i then C (a^n*c) * privateMonomial q else 0) * (rows j).polynomial) =
          C (a^n*c) * privateMonomial q * (rows i).polynomial := by
        rw [sum_eq_single_of_mem i (mem_univ i)]
        · simp only [ite_true]
        · intro j _ hj
          rw [ite_eq_right (fun e => (hj e).elim),zero_mul]
      change C (a^(n+1)) * privateMonomial u = remainder + ∑ j, quotient j * (rows j).polynomial
      have commute : (∑ v ∈ t, (C (a^n) : PrivatePolynomial Y X) *
            (C (F v)*privateMonomial (q+v))) =
          ∑ v ∈ t, C (F v) * (C (a^n)*privateMonomial (q+v)) := by
        apply sum_congr rfl
        intro v _
        exact mul_left_comm (C (a^n) : PrivatePolynomial Y X) (C (F v)) (privateMonomial (q+v))
      rw [pow_succ,map_mul,mul_assoc,step,mul_sub (C (a^n) : PrivatePolynomial Y X),Finset.mul_sum,
        commute,tails]
      have qsplit (j : Fin k) : quotient j * (rows j).polynomial =
          (if j=i then C (a^n*c) * privateMonomial q else 0) * (rows j).polynomial -
            (∑ v ∈ t, C (F v) * Q v j) * (rows j).polynomial :=
        sub_mul (if j=i then C (a^n*c) * privateMonomial q else 0 : PrivatePolynomial Y X)
          (∑ v ∈ t, C (F v) * Q v j) (rows j).polynomial
      rw [show (∑ j, quotient j * (rows j).polynomial) =
          C (a^n*c) * privateMonomial q * (rows i).polynomial -
            ∑ j, (∑ v ∈ t, C (F v) * Q v j) * (rows j).polynomial by
        simp_rw [qsplit]
        let A₁ (j : Fin k) : PrivatePolynomial Y X :=
          (if j=i then C (a^n*c) * privateMonomial q else 0) * (rows j).polynomial
        let A₂ (j : Fin k) : PrivatePolynomial Y X :=
          (∑ v ∈ t, C (F v)*Q v j)*(rows j).polynomial
        change (∑ j, (A₁ j - A₂ j)) =
          C (a^n*c) * privateMonomial q * (rows i).polynomial - ∑ j, A₂ j
        exact (sum_sub_distrib (s:=univ) (f:=A₁) (g:=A₂)).trans
          (congrArg (fun x : PrivatePolynomial Y X => x - ∑ j, A₂ j) leading)]
      have csplit : (C (a^n) : PrivatePolynomial Y X) *
          (C c * privateMonomial q * (rows i).polynomial) =
          C (a^n*c) * privateMonomial q * (rows i).polynomial := by
        simp only [map_mul,mul_assoc]
      rw [csplit]
      exact splitSubtraction (A:=PrivatePolynomial Y X) _ _ _
    · intro j
      apply ColumnBounds.sub _ (sumBounds (fun v => Q v j) (fun v hv => qDegree v hv j))
      split
      · exact main
      · exact ColumnBounds.zero

end
end I4Contacto
