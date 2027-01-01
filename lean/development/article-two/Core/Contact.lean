import Core.ContactStatement
import Core.Paths
noncomputable section
namespace II108
open MvPolynomial Filter Finset II105
open scoped Classical
theorem major {J : Type} (P : MvPolynomial J ℝ) (p : J → Polynomial ℝ) :
    ∃ B : Polynomial ℝ, ∀ k : ℕ, ∀ a : J → ℝ, (∀ i, |a i| ≤ (p i).eval (k:ℝ)) →
      |eval a P| ≤ B.eval (k:ℝ) := by
  induction P using induction_on with
  | C c => exact ⟨Polynomial.C |c|,by intros; simp⟩
  | add P Q hp hq =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨B+D,fun k a h => ?_⟩
    rw [map_add,Polynomial.eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hB k a h) (hD k a h))
  | mul_X P i hp =>
    obtain ⟨B,hB⟩ := hp
    refine ⟨B*p i,fun k a h => ?_⟩
    rw [map_mul,eval_X,abs_mul,Polynomial.eval_mul]
    exact mul_le_mul (hB k a h) (h i) (abs_nonneg _) ((abs_nonneg _).trans (hB k a h))

variable {E : Type} [Field E] {m : ℕ}
theorem mixed (Q : MvPolynomial (Option (Fin m)) E) (hn : Q ≠ 0) (a b : ℝ)
    (hz : ∀ u ∈ Q.support, ((u.sum fun i e => if i.isSome then e else 0) : ℝ) ≤ a)
    (hx : Real.log (2+Q.degreeOf none) ≤ b) :
    Real.log (max 2 Q.totalDegree : ℕ) ≤ b + (a+1) := by
  have ne : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hn)
  have ap : 0 ≤ a := by
    obtain ⟨u,hu⟩ := ne
    apply le_trans _ (hz u hu)
    exact Finset.sum_nonneg fun i _ => by dsimp only; split <;> positivity
  have h : (Q.totalDegree:ℝ) ≤ (Q.degreeOf none:ℝ) + a := by
    obtain ⟨u,hu,eq⟩ := Finset.exists_mem_eq_sup Q.support ne (fun u => u.sum fun _ e => e)
    have split : (u.sum fun _ e => e) =
        (u.sum fun i e => if none = i then e else 0) +
        (u.sum fun i e => if i.isSome then e else 0) := by
      rw [← Finsupp.sum_add]
      apply Finsupp.sum_congr
      intro i _
      cases i <;> simp
    rw [totalDegree,eq,split,Nat.cast_add]
    refine add_le_add ?_ (le_trans ?_ (hz u hu))
    swap
    · simp [Finsupp.sum,Nat.cast_sum,apply_ite]
    rw [Finsupp.sum_ite_eq u none (fun _ e => e)]
    split
    · exact_mod_cast monomial_le_degreeOf none hu
    · simp
  have hd : ((max 2 Q.totalDegree : ℕ):ℝ) ≤ (2+(Q.degreeOf none:ℝ))*(2+a) := by
    rw [Nat.cast_max]
    push_cast
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Q.degreeOf none)]
  apply (Real.log_le_log (by positivity) hd).trans
  rw [Real.log_mul (by positivity) (by positivity)]
  exact add_le_add hx (by linarith [Real.log_le_sub_one_of_pos (show 0 < 2+a by positivity)])

theorem emptyCoeff [IsEmpty (Fin m)] (Z : Fin m → PowerSeries E)
    (Q : MvPolynomial (Option (Fin m)) E) (n : ℕ) :
    PowerSeries.coeff n (germ Z Q) = Q.coeff (Finsupp.single none n) := by
  unfold germ
  induction Q using induction_on generalizing n with
  | C c =>
    rw [aeval_C,coeff_C]
    change PowerSeries.coeff n (PowerSeries.C c) = _
    have e : (0 : Option (Fin m) →₀ ℕ) = Finsupp.single none n ↔ n = 0 := by
      constructor
      · intro h; simpa using (congrArg (fun u : Option (Fin m) →₀ ℕ => u none) h.symm)
      · intro h; simp [h]
    simp [PowerSeries.coeff_C,e]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,MvPolynomial.coeff_add]
  | mul_X P i hp =>
    cases i with
    | some i => exact isEmptyElim i
    | none =>
      rw [map_mul,aeval_X]
      cases n with
      | zero => simp [coeff_mul_X']
      | succ n =>
        rw [Finsupp.single_add,coeff_mul_X]
        exact (PowerSeries.coeff_succ_mul_X _ _).trans (hp n)

theorem emptyOrder [IsEmpty (Fin m)] (Z : Fin m → PowerSeries E)
    (Q : MvPolynomial (Option (Fin m)) E) (hn : Q ≠ 0) :
    finiteOrderLE (germ Z Q) (Real.log (2+Q.degreeOf none)) := by
  obtain ⟨u,hu⟩ : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hn)
  have e : Finsupp.single none (u none) = u := by
    apply Finsupp.ext; intro i
    cases i with
    | none => simp
    | some i => exact isEmptyElim i
  refine ⟨u none,by rw [emptyCoeff,e];exact mem_support_iff.mp hu,?_⟩
  exact Real.log_le_log (by positivity) (by gcongr; exact monomial_le_degreeOf none hu)

theorem convertContact {U : Type} (label : U → ℕ) (Z : U → PowerSeries E)
    (hu : UniformContact label Z)
    (t : ℕ → ℕ) (idx : ∀ k, Fin (t k) ↪ U)
    (L : ℕ → ℕ) (hp : ∀ k, 1 ≤ L k) (hl : ∀ k i, label (idx k i) ≤ L k)
    (p r : Polynomial ℝ) (size : ∀ k, (t k : ℝ) ≤ p.eval (k:ℝ))
    (logs : ∀ k, Real.log (L k) ≤ r.eval (k:ℝ)) :
    ContactInput t (fun k => Z ∘ idx k) := by
  obtain ⟨B,hB⟩ := hu
  intro a b _ _
  obtain ⟨P,hP⟩ := major B ![p,r,b + (a + 1)]
  refine ⟨P^2+b^2+2,Eventually.of_forall ?_⟩
  intro k Q hn hz hx
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat]
  by_cases ht : 0 < t k
  · let D := max 2 Q.totalDegree
    let x := (univ.image (label ∘ idx k)).card
    obtain ⟨n,hne,hw⟩ := hB _ D (L k) (idx k) ht (le_max_left _ _) (hl k) Q hn (le_max_right _ _)
    have h := hP k ![(x:ℝ),Real.log (L k),Real.log D] (by
      intro i
      fin_cases i
      · change |(x:ℝ)| ≤ p.eval (k:ℝ)
        rw [abs_of_nonneg (Nat.cast_nonneg x)]
        exact le_trans (Nat.cast_le.mpr (show x ≤ t k by simpa [x] using
          (Finset.card_image_le (s := univ) (f := label ∘ idx k)))) (size k)
      · have nonneg := Real.log_nonneg (show (1:ℝ) ≤ L k by exact_mod_cast hp k)
        simpa [abs_of_nonneg nonneg] using logs k
      · have nonneg := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D by unfold D;omega))
        change |Real.log D| ≤ (b + (a + 1)).eval (k:ℝ)
        rw [abs_of_nonneg nonneg,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact mixed Q hn _ _ hz hx)
    refine ⟨n,hne,?_⟩
    have le := hw.trans ((le_abs_self _).trans h)
    nlinarith [sq_nonneg (P.eval (k:ℝ)-1),sq_nonneg (b.eval (k:ℝ))]
  · haveI : IsEmpty (Fin (t k)) := ⟨fun i => (ht (Nat.zero_lt_of_lt i.isLt)).elim⟩
    obtain ⟨n,hne,hw⟩ := emptyOrder (Z ∘ idx k) Q hn
    exact ⟨n,hne,by nlinarith [sq_nonneg (b.eval (k:ℝ)-1),sq_nonneg (P.eval (k:ℝ))]⟩
