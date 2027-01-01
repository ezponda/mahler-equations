import ArticleOne.I4ContactoRotatedGrlexColumns

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- View polynomials collected by private exponent in the free ring in all variables. -/
def flattenGrlex {Y J : Type} : PrivatePolynomial Y J →+* MinorRing Y J :=
  eval₂Hom (aeval (assign (minorZ Y J) minorSlow)).toRingHom minorPrivate

theorem flattenGrlexC {Y J : Type} (a : Form Y) :
    flattenGrlex (C a : PrivatePolynomial Y J) = aeval (assign (minorZ Y J) minorSlow) a :=
  eval₂Hom_C _ _ _

theorem flattenGrlexMonomial {Y J : Type} [Fintype J] (v : J →₀ ℕ) (a : Form Y) :
    flattenGrlex (monomial v a) =
      aeval (assign (minorZ Y J) minorSlow) a * powers minorPrivate (⇑v) := by
  rw [flattenGrlex,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem flattenGrlexEval {Y J : Type} (y : Y → Series) (x : J → Series)
    (Q : PrivatePolynomial Y J) :
    aeval (assign PowerSeries.X (Sum.elim y x)) (flattenGrlex Q) =
      eval₂Hom (aeval (assign PowerSeries.X y)).toRingHom x Q := by
  let e : MinorRing Y J →ₐ[K] Series := aeval (assign PowerSeries.X (Sum.elim y x))
  let a : Form Y →ₐ[K] MinorRing Y J := aeval (assign (minorZ Y J) minorSlow)
  change e.toRingHom (eval₂Hom a.toRingHom minorPrivate Q) = _
  rw [MvPolynomial.map_eval₂Hom]
  have coeff : e.toRingHom.comp a.toRingHom = (aeval (assign PowerSeries.X y)).toRingHom := by
    exact RingHom.ext fun T => minorSlowEval PowerSeries.X y x T
  have vars : (fun i : J => e.toRingHom (minorPrivate i)) = x := by
    funext j
    simp [e,minorPrivate,assign]
  rw [coeff,vars]

/-- Extending the cleared identities linearly over K gives the actual
quotient and remainder columns of an expanded input. -/
theorem grlexColumnLinear {Y J I : Type} (s : Finset I)
    (v : I → J →₀ ℕ) (c : I → K) {h d ℓ : ℕ} {ok : (J →₀ ℕ) → Prop}
    {k : ℕ} (E : Fin k → PrivatePolynomial Y J) (D : Form Y)
    (divide : ∀ i ∈ s, ∃ (R : PrivatePolynomial Y J) (Q : Fin k → PrivatePolynomial Y J),
      C D * privateMonomial (v i) = R + ∑ j, Q j * E j ∧
        ColumnBounds h d ok R ∧
        ∀ j, ColumnBounds h d (fun w => w.degree ≤ ℓ) (Q j)) :
    ∃ (R : PrivatePolynomial Y J) (Q : Fin k → PrivatePolynomial Y J),
      C D * (∑ i ∈ s, monomial (v i) (C (c i))) = R + ∑ j, Q j * E j ∧
        ColumnBounds h d ok R ∧ ∀ j, ColumnBounds h d (fun w => w.degree ≤ ℓ) (Q j) := by
  choose! R Q eq rDeg qDeg using divide
  let scale (i : I) := (C (C (c i)) : PrivatePolynomial Y J)
  refine ⟨∑ i ∈ s, scale i * R i,fun j => ∑ i ∈ s, scale i * Q i j,?_,?_,?_⟩
  · rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ s, (scale i * R i + ∑ j, scale i * Q i j * E j) := by
        apply sum_congr rfl
        intro i hi
        have step := congrArg (scale i * ·) (eq i hi)
        rw [mul_add,Finset.mul_sum] at step
        convert step using 1
        · have e : monomial (v i) (C (c i)) = scale i * privateMonomial (v i) := by
            simp only [scale,privateMonomial,C_mul_monomial,mul_one]
          rw [e]
          exact mul_left_comm (C D) (scale i) (privateMonomial (v i))
        · simp only [mul_assoc]
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        rw [sum_comm]
        simp only [sum_mul]
  · apply ColumnBounds.sum
    intro i hi
    simpa only [zero_add] using ColumnBounds.scale (degreesConst (h:=0) (d:=0) (c i)) (rDeg i hi)
  · intro j
    apply ColumnBounds.sum
    intro i hi
    simpa only [zero_add] using ColumnBounds.scale (degreesConst (h:=0) (d:=0) (c i)) (qDeg i hi j)

theorem grlexDivideExpanded {Y J : Type} {h d ℓ : ℕ} {ok : (J →₀ ℕ) → Prop}
    {k : ℕ} (E : Fin k → PrivatePolynomial Y J) (D : Form Y)
    (divide : ∀ u : J →₀ ℕ, u.degree ≤ ℓ →
      ∃ (R : PrivatePolynomial Y J) (Q : Fin k → PrivatePolynomial Y J),
        C D * privateMonomial u = R + ∑ j, Q j * E j ∧
          ColumnBounds h d ok R ∧ ∀ j, ColumnBounds h d (fun w => w.degree ≤ ℓ) (Q j))
    (P : MvPolynomial J K) (cap : P.totalDegree ≤ ℓ) :
    ∃ (R : PrivatePolynomial Y J) (Q : Fin k → PrivatePolynomial Y J),
      C D * MvPolynomial.map (C : K →+* Form Y) P = R + ∑ j, Q j * E j ∧
        ColumnBounds h d ok R ∧ ∀ j, ColumnBounds h d (fun w => w.degree ≤ ℓ) (Q j) := by
  have mapped : MvPolynomial.map (C : K →+* Form Y) P =
      ∑ v ∈ P.support, monomial v (C (P.coeff v)) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum,map_monomial]
  rw [mapped]
  exact grlexColumnLinear P.support id P.coeff E D (fun v hv => divide v ((le_totalDegree hv).trans cap))

/-- The expanded monomial in differences has total degree at most the box cutoff. -/
theorem differencePowerBoxDegree {k r m : ℕ} (i : FirstMinorColumns k r m) :
    (powers (differences fun j : Blocks (k+1) r => (X j : MvPolynomial (Blocks (k+1) r) K))
      (fun j => (i j).val)).totalDegree ≤ Fintype.card (Blocks k r)*m := by
  let x (j : Blocks k r) := differences (fun j : Blocks (k+1) r => (X j : MvPolynomial (Blocks (k+1) r) K)) j
  have deg (j : Blocks k r) : (x j).totalDegree ≤ 1 := by
    unfold x differences
    exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have power (j : Blocks k r) : (x j ^ (i j).val).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans (by
      have e := Nat.mul_le_mul_left (i j).val (deg j)
      rw [mul_one] at e
      exact e.trans (Nat.le_of_lt_succ (i j).isLt))
  have product (s : Finset (Blocks k r)) : (∏ j ∈ s, x j ^ (i j).val).totalDegree ≤ s.card*m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj,card_insert_of_notMem hj,Nat.succ_mul,add_comm (s.card*m) m]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (power j) ih)
  simpa only [powers,card_univ,x] using product univ

theorem flattenDifferencePower {Y : Type} {k r m : ℕ} (i : FirstMinorColumns k r m) :
    flattenGrlex (Y:=Y) (MvPolynomial.map (C : K →+* Form Y)
      (powers (differences fun j : Blocks (k+1) r => (X j : MvPolynomial (Blocks (k+1) r) K))
      (fun j => (i j).val))) = powers (differences minorPrivate) (fun j => (i j).val) := by
  simp [powers,differences,flattenGrlex]

/-- Each grlex remainder fits the common row universe at private cutoff ℓ. -/
theorem flattenGrlexStrip {Y : Type} [Fintype Y] {k r h D ℓ d : ℕ}
    (m : Fin k → BlockExponent k (r+1))
    (localLead : ∀ j, inPrivateBlock j (m j) ∧ (m j).degree ≤ d)
    (R : PrivatePolynomial Y (Blocks k r))
    (bound : ColumnBounds h D (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) R) :
    flattenGrlex R ∈ strip (minorZ Y (Blocks k r)) minorSlow minorPrivate h D
      (fun v => mass (fun _ => 1) v ≤ ℓ ∧ reducedBlock d v) := by
  rw [R.as_sum,map_sum]
  apply Submodule.sum_mem
  intro v hv
  obtain ⟨cap,standard⟩ := bound.2 v hv
  rw [flattenGrlexMonomial]
  apply fixedStrip _ _ _ (bound.1 v)
  constructor
  · simpa only [mass,one_mul,Finsupp.degree_eq_sum] using cap
  · apply avoidsLeading_reducedBlock _ standard
    intro i j
    refine ⟨?_,(localLead i).1 j⟩
    apply le_trans _ (localLead i).2
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (f:=fun a => m i a) (fun _ _ => Nat.zero_le _) (mem_univ j)

end
end I4Contacto
