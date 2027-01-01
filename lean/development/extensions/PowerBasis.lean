import Symbols
import FirstPowers

/-!
Numerical pivots from an actual reduced symbol, for the first N powers
in Article I and the step application in the supplement.
-/
set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset
open scoped Classical
noncomputable section
namespace BetaI.PowerBasis
variable {S : Alphabet}

open MvPolynomial
/-- The order on dilation labels is multiplicative and has no ties.
In particular the terminal coefficient has no cancellation. -/
theorem endTerm (hs : PrimeSet S) {P Q : MvPolynomial S K}
    {a b : Expn S} (ha : a ∈ P.support) (hb : b ∈ Q.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (qb : ∀ i ∈ Q.support, index S i ≤ index S b) :
    a + b ∈ (P * Q).support := by
  rw [mem_support_iff, coeff_mul, sum_eq_single_of_mem (a,b)
    (show (a,b) ∈ antidiagonal (a + b) from mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  rintro ⟨i,j⟩ hij hne
  change P.coeff i * Q.coeff j = 0
  by_contra ht
  have hpi := pa i (mem_support_iff.mpr (left_ne_zero_of_mul ht))
  have hqj := qb j (mem_support_iff.mpr (right_ne_zero_of_mul ht))
  have eq : i + j = a + b := mem_antidiagonal.mp hij
  have hi : index S i ≠ index S a := by
    intro he
    have := indexInj hs he
    subst i
    exact hne (Prod.ext rfl (add_left_cancel eq))
  have lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hpi hi)
    (indexPos hs j)) (Nat.mul_le_mul_left (index S a) hqj)
  rw [← indexAdd, ← indexAdd, eq] at lt
  exact lt_irrefl _ lt

abbrev Pol (S : Alphabet) := MvPolynomial S K
def term (a : Expn S) : Pol S := monomial a 1

variable {V : Type} [AddCommGroup V] [Module K V]

theorem independent (hs : PrimeSet S) (L : Pol S →ₗ[K] V)
    (P : Pol S) (ker : ∀ C, L C = 0 ↔ P ∣ C)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (u : ℕ → Expn S) (hu : ∀ n ∈ Icc 1 N, index S (u n) = n) :
    LinearIndependent K (fun n : ↥(FirstPowers.kept N (index S a)) => L (term (u n))) := by
  let T := FirstPowers.kept N (index S a)
  let spec (n : ↥T) : 1 ≤ n.val ∧ n.val ≤ N ∧ ¬ index S a ∣ n.val := (FirstPowers.mem_kept (indexPos hs a)).mp n.property
  have eu (n : ↥T) : index S (u n) = n := hu n (mem_Icc.mpr ⟨(spec n).1, (spec n).2.1⟩)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let C : Pol S := ∑ n : ↥T, c n • term (u n)
  have hz : L C = 0 := by simpa only [C, map_sum, map_smul] using hc
  obtain ⟨Q, hQ⟩ := (ker C).mp hz
  have z : Q = 0 := by
    by_contra hn
    obtain ⟨b,hb,qb⟩ := exists_max_image Q.support (index S) (support_nonempty.mpr hn)
    have h := endTerm hs ha hb pa qb
    rw [← hQ, mem_support_iff] at h
    apply h
    simp only [C, coeff_sum]
    apply sum_eq_zero
    intro n _
    have ne : u n ≠ a + b := by
      intro he
      apply (spec n).2.2
      refine ⟨index S b, ?_⟩
      rw [← eu n, he, indexAdd]
    simp [term, ne]
  rw [z,mul_zero] at hQ
  intro n
  have h := congrArg (fun p : Pol S => p.coeff (u n)) hQ
  change C.coeff (u n) = _ at h
  rw [show C = ∑ n : ↥T, c n • term (u n) from rfl, coeff_sum,
      sum_eq_single_of_mem n (mem_univ n)] at h
  · simpa [term] using h
  · intro j _ hj
    have ne : u j ≠ u n := fun he => hj (Subtype.ext
      ((eu j).symm.trans ((congrArg (index S) he).trans (eu n))))
    simp [term, ne]

/-- The denominator recurrence reduces each deleted monomial to smaller labels. -/
theorem spanning (hs : PrimeSet S) (L : Pol S →ₗ[K] V)
    (P : Pol S) (ker : ∀ C, L C = 0 ↔ P ∣ C)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (u : ℕ → Expn S) (hu : ∀ n ∈ Icc 1 N, index S (u n) = n) :
    ∀ n ∈ Icc 1 N, L (term (u n)) ∈ Submodule.span K
      (Set.range (fun n : ↥(FirstPowers.kept N (index S a)) => L (term (u n)))) := by
  let T := FirstPowers.kept N (index S a)
  let W := Submodule.span K (Set.range (fun n : ↥T => L (term (u n))))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : index S a ∣ n
    · obtain ⟨k, hk⟩ := h
      have ha0 := indexPos hs a
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have kpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [hk,this] at lo
      have hkn : k ≤ n := (Nat.le_mul_of_pos_left k ha0).trans_eq hk.symm
      let b := u k
      have eb : index S b = k := hu k (mem_Icc.mpr ⟨kpos, hkn.trans hi⟩)
      have main : a + b = u n := by
        apply indexInj hs
        rw [indexAdd, eb, hu n hn, ← hk]
      have row : (∑ e ∈ P.support, P.coeff e • L (term (e+b))) = 0 := by
        have h0 := (ker (P * term b)).mpr (dvd_mul_right P _)
        rw [P.as_sum, sum_mul, map_sum] at h0
        refine Eq.trans ?_ h0
        apply sum_congr rfl
        intro e _
        rw [← map_smul]
        simp [term, smul_monomial]
      rw [← add_sum_erase _ _ ha, main] at row
      have rest : (∑ e ∈ P.support.erase a, P.coeff e • L (term (e+b))) ∈ W := by
        apply Submodule.sum_mem
        intro e he
        apply W.smul_mem
        obtain ⟨ne,em⟩ := mem_erase.mp he
        have lt : index S e < index S a :=
          lt_of_le_of_ne (pa e em) (fun eq => ne (indexInj hs eq))
        have lower : index S (e+b) < n := by
          rw [indexAdd,eb,hk]
          exact Nat.mul_lt_mul_of_pos_right lt kpos
        have hm := mem_Icc.mpr ⟨show 1 ≤ index S (e+b) from indexPos hs _, lower.le.trans hi⟩
        have eq := indexInj hs (hu _ hm)
        have mem := ih _ lower hm
        rw [eq] at mem
        exact mem
      apply (W.smul_mem_iff (mem_support_iff.mp ha)).mp
      rw [eq_neg_of_add_eq_zero_left row]
      exact W.neg_mem rest
    · have hkeep : n ∈ T := (FirstPowers.mem_kept (indexPos hs a)).mpr
        ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2, h⟩
      exact Submodule.subset_span ⟨⟨n,hkeep⟩, rfl⟩

/-- This map uses the same class quotient as I4Base.Operators. -/
def operate (B : RowRing S) : Pol S →ₗ[K] (RowRing S ⧸ polynomialRows S) :=
  (polynomialRows S).mkQ.comp ((LinearMap.mulRight K B).comp (rowInclusion S))

theorem reduced (B : RowRing S) {P U : Pol S}
    (eq : (P : RowRing S) * B = U) (red : IsRelPrime P U) (C : Pol S) :
    operate B C = 0 ↔ P ∣ C := by
  change (polynomialRows S).mkQ ((C : RowRing S) * B) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_polynomialRows]
  exact (exists_congr (fun _ => eq_comm)).trans (Symbols.clears_iff eq red)

theorem numericalRank (hs : PrimeSet S) (L : Pol S →ₗ[K] V)
    (P : Pol S) (ker : ∀ C, L C = 0 ↔ P ∣ C)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (u : ℕ → Expn S) (hu : ∀ n ∈ Icc 1 N, index S (u n) = n) :
    Module.finrank K (Submodule.span K
      (Set.range (fun n : ↥(Icc 1 N) => L (term (u n))))) = N - N / index S a := by
  let T := FirstPowers.kept N (index S a)
  have heq : Submodule.span K (Set.range (fun n : ↥(Icc 1 N) => L (term (u n)))) =
      Submodule.span K (Set.range (fun n : ↥T => L (term (u n)))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact spanning hs L P ker a ha pa N u hu _ n.property
    · apply Submodule.span_mono
      rintro _ ⟨n,rfl⟩
      exact ⟨⟨n.val,(mem_sdiff.mp n.property).1⟩,rfl⟩
  rw [heq, finrank_span_eq_card (independent hs L P ker a ha pa N u hu),
      Fintype.card_coe, FirstPowers.card_kept _ _ (indexPos hs a)]

variable {Λ : Labels}

/-- A finite family of seed columns, acted on by one polynomial. -/
def columns (B : Λ → RowRing S) :
    Pol S →ₗ[K] (Λ → RowRing S ⧸ polynomialRows S) :=
  LinearMap.pi (fun j => operate (B j))

def shift (B : Λ → RowRing S) (u : ℕ → Expn S) (n : ℕ) (j : Λ) : RowRing S :=
  (term (u n) : RowRing S) * B j

theorem columnKernel (B : Λ → RowRing S) (den num : Λ → Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : Pol S) (lcm : ∀ C : Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (C : Pol S) : columns B C = 0 ↔ P ∣ C := by
  rw [← lcm, funext_iff]
  exact forall_congr' (fun j => reduced _ (eq j) (red j) C)

/-- The first-powers count in the article's functional rank. The lcm is
specified by its universal property. No relation rows are assumed. -/
theorem count (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : Pol S) (lcm : ∀ C : Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (u : ℕ → Expn S) (hu : ∀ n ∈ Icc 1 N, index S (u n) = n) :
    ArticleI.classRank (fun n : ↥(Icc 1 N) => action hs (shift B u n)) =
      N - N / index S a := by
  have reg (n : ↥(Icc 1 N)) (j : Λ) : RegularOperator S (shift B u n j) := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
    refine ⟨term (u n) * w, P, unit, ?_⟩
    rw [shift, mul_left_comm, hw, MvPolynomial.coe_mul]
  rw [actionRank hs (fun n : ↥(Icc 1 N) => shift B u n) reg]
  exact numericalRank hs (columns B) P (columnKernel B den num eq red P lcm) a ha pa N u hu

open I4Contacto.Angles

theorem shiftEq (hs : PrimeSet S) (B : Λ → RowRing S) (u : ℕ → Expn S)
    (n : ℕ) (hu : index S (u n) = n) :
    action hs (shift B u n) = ArticleI.V n (action hs B) := by
  conv => rhs; arg 1; rw [← hu]
  rw [← opMonomial]
  obtain ⟨m, hm⟩ := opLinear hs (term (u n))
  change _ = applyOp S (term (u n)) (action hs B)
  rw [← hm, action, action, map_sum]
  apply sum_congr rfl
  intro j _
  rw [hm, operateRow_polynomial_mul]
  rfl

def degreeAt {F I : Type} [Field F] (φ : K →+* F) (y : I → F) : Cardinal :=
  let _ := φ.toAlgebra
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y))

theorem powerValue {F : Type} [NormedField F] (φ : K →+* F) (α : K)
    (f : Series) (n : ℕ) (hn : 0 < n) :
    (∑' r, placeTerm φ (φ α) (ArticleI.V n f) r) =
      ∑' r, placeTerm φ (φ (α^n)) f r := by
  have inj : Function.Injective (fun r : ℕ => n * r) := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left hn he
  have hz : ∀ r ∉ Set.range (fun j : ℕ => n * j),
      placeTerm φ (φ α) (ArticleI.V n f) r = 0 := by
    intro r hr
    have nd : ¬ n ∣ r := fun ⟨j,hj⟩ => hr ⟨j,hj.symm⟩
    simp [placeTerm,ArticleI.V,nd]
  rw [← inj.tsum_eq (f := placeTerm φ (φ α) (ArticleI.V n f))
    (fun r hr => by
      by_contra hneg
      exact hr (hz r hneg))]
  apply tsum_congr
  intro r
  simp only [placeTerm, ArticleI.V, PowerSeries.coeff_mk, dvd_mul_right, ite_true,
    Nat.mul_div_cancel_left _ hn, map_pow, pow_mul]

/-- Two directions. Transfer the count to the actual dilates in a fixed
contracting realization. No choice of an auxiliary place occurs. -/
theorem atPlace {E : Type} [Field E] [NumberField E]
    (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : Pol S) (lcm : ∀ C : Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (hd : Bridge.dim P.support ≤ 2)
    (a : Expn S) (ha : a ∈ P.support)
    (pa : ∀ i ∈ P.support, index S i ≤ index S a)
    (N : ℕ) (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S)
    {α : K} (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    degreeAt φ (fun n : ↥(Icc 1 N) =>
      ∑' r, placeTerm φ (φ (α^n.val)) (action hs B) r) =
      ((N - N / index S a : ℕ) : Cardinal) := by
  have lab (n : ℕ) : ∃ e : Expn S, n ∈ Icc 1 N → index S e = n := by
    by_cases h : n ∈ Icc 1 N
    · obtain ⟨e,he⟩ := indexCovers hs (mem_Icc.mp h).1 (sub n h)
      exact ⟨e, fun _ => he⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose u hu using lab
  let A (n : ↥(Icc 1 N)) := shift B u n.val
  have clear (n : ↥(Icc 1 N)) (j : Λ) :
      ∃ b : Pol S, (P : RowRing S) * A n j = b := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
    refine ⟨term (u n.val) * w,?_⟩
    rw [show A n j = (term (u n.val) : RowRing S) * B j from rfl,
      mul_left_comm, hw, MvPolynomial.coe_mul]
  have h := (Symbols.atPlace hs A P unit clear hd v φ nz lt).1.1
  have hcount := count hs B den num eq red P lcm unit a ha pa N u hu
  have rep : (fun n : ↥(Icc 1 N) => ArticleI.V n.val (action hs B)) =
      (fun n : ↥(Icc 1 N) => action hs (A n)) := by
    funext n
    exact (shiftEq hs B u n (hu _ n.property)).symm
  have evalEq : (fun n : ↥(Icc 1 N) =>
      ∑' r, placeTerm φ (φ (α^n.val)) (action hs B) r) =
      values51 φ α (fun n : ↥(Icc 1 N) => ArticleI.V n.val (action hs B)) := by
    funext n
    exact (powerValue φ α (action hs B) n.val (mem_Icc.mp n.property).1).symm
  rw [evalEq, rep]
  exact h.trans (congrArg (fun m : ℕ => (m : Cardinal)) hcount)

end BetaI.PowerBasis
end
