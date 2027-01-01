import CandidateI.Printed.Geometric
import CandidateI.Printed.Cover

/-!
# The two examples after Theorem 2.8 (`face`)

Article I, Section 2 (`operators.tex`, lines 380 to 397). For three distinct primes, with variables
`X`, `Y`, `Z`:

* `face_example`: the fraction `(1 - X - Y - XZ)⁻¹`. Its support is the set of all `(a, b, j)` with
  `0 ≤ j ≤ a`; it has no strict cover; Theorem 2.8 does not apply for any choice of the face and of
  the distinguished prime; and the only limiting direction with no share of the prime of `X` is that
  of `Y`, so Theorem 9.2 applies.
* `face_example_share`: the fraction `(1 - X - XY - XZ)⁻¹`. The prime of `X` contributes at least a
  fixed positive proportion of the logarithm of every supported dilation, so condition (ii) of
  Theorem 2.8 holds with that prime, and a single region suffices in Theorem 6.3.
* `not_face`: the argument for "Theorem 2.8 does not apply": a sequence of exponents whose
  coordinates tend to infinity while the share of the distinguished prime tends to zero.

The fraction is applied to one seed `Θ`; the support does not depend on it.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial
open CandidateI.Thin CandidateI.Thin.TraceTest
open CandidateI.Thin.Final (listSupport limitingSupport trace)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet}

/-- The list consisting of the single symbol `B`, at the seed `Θ`. -/
def oneSymbol (Θ : Option Label) (B : RowRing S) : Unit → ({Θ} : Labels) → RowRing S :=
  fun _ _ => B

theorem mem_oneSymbol {Θ : Option Label} {B : RowRing S} {s : ℕ} :
    s ∈ listSupport (oneSymbol Θ B) ↔ ∃ a, MvPowerSeries.coeff a B ≠ 0 ∧ s = index S a :=
  ⟨fun ⟨_, _, a, h, e⟩ => ⟨a, h, e⟩,
    fun ⟨a, h, e⟩ => ⟨(), ⟨Θ, Finset.mem_singleton_self Θ⟩, a, h, e⟩⟩

/-- **The sequences in the example after Theorem 2.8.** Let `T` contain the dilations of exponents
`a_k` whose entry at the distinguished prime `P` is `k`, whose entry at some prime is `k²`, and with
entry at least `k` at a third prime. Then the support condition of Theorem 2.8 fails for `T`, the
face `P, Q` and the distinguished prime `P`, for all constants and all finite families of bases. -/
theorem not_face (hS : PrimeSet S) {P Q R φ : S} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (T : Set ℕ) (a : ℕ → S →₀ ℕ) (slow : ∀ k, a k P = k) (fast : ∀ k, a k φ = k ^ 2)
    (third : ∀ k, k ≤ a k R) (mem : ∀ k, index S (a k) ∈ T) {c Γ : ℝ} (hc : 0 < c) (hΓ : 1 ≤ Γ)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ T,
      (s : ℝ) / (((P : ℕ) : ℝ) ^ s.factorization P * ((Q : ℕ) : ℝ) ^ s.factorization Q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization P : ℝ) * Real.log ((P : ℕ) : ℝ) ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  intro cond
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have lP : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  let V : ℕ := ∑ i, (b i).factorization φ
  obtain ⟨k, hk⟩ := exists_nat_ge (max (Γ + V + 1) ((Γ + Real.log ((P : ℕ) : ℝ) + 1) / (c * Real.log 2)))
  have k1 : Γ + V + 1 ≤ k := (le_max_left _ _).trans hk
  have k2 : Γ + Real.log ((P : ℕ) : ℝ) + 1 ≤ k * (c * Real.log 2) :=
    (div_le_iff₀ (mul_pos hc l2)).mp ((le_max_right _ _).trans hk)
  have V0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have kΓ : Γ < k := by linarith
  have k0 : (1 : ℝ) ≤ k := by linarith
  have fac (ℓ : S) : (index S (a k)).factorization ℓ = a k ℓ := indexFactor hS (a k) ℓ
  rcases cond _ (mem k) with h | h | ⟨i, u, j, u1, uΓ, eq⟩
  · -- (i): the third prime divides the dilation at least `k` times
    rw [fac, fac] at h
    have pP := (hS P P.property).pos
    have pQ := (hS Q Q.property).pos
    have part : (P : ℕ) ^ a k P * ((Q : ℕ) ^ a k Q * (R : ℕ) ^ a k R) ≤ index S (a k) := by
      have sub := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ {P, Q, R})
        (f := fun ℓ : S => (ℓ : ℕ) ^ a k ℓ)
        fun ℓ _ _ => Nat.one_le_pow _ _ (hS ℓ ℓ.property).pos
      rwa [Finset.prod_insert (by simp [hPQ, hPR]), Finset.prod_insert (by simp [hQR]),
        Finset.prod_singleton] at sub
    have den : (0 : ℝ) < ((P : ℕ) : ℝ) ^ a k P * ((Q : ℕ) : ℝ) ^ a k Q := by positivity
    have big : ((R : ℕ) : ℝ) ^ a k R ≤ Γ := by
      refine le_trans ?_ h
      rw [le_div_iff₀ den]
      have := (Nat.cast_le (α := ℝ)).mpr part
      push_cast at this
      calc ((R : ℕ) : ℝ) ^ a k R * (((P : ℕ) : ℝ) ^ a k P * ((Q : ℕ) : ℝ) ^ a k Q)
          = ((P : ℕ) : ℝ) ^ a k P * (((Q : ℕ) : ℝ) ^ a k Q * ((R : ℕ) : ℝ) ^ a k R) := by ring
        _ ≤ _ := this
    have low : k < (R : ℕ) ^ a k R :=
      Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_right (by norm_num) (third k)).trans
        (Nat.pow_le_pow_left (hS R R.property).two_le _))
    have low' : (k : ℝ) < ((R : ℕ) : ℝ) ^ a k R := by exact_mod_cast low
    linarith
  · -- (ii): the share of the distinguished prime tends to zero
    rw [fac, slow, log_index hS] at h
    have lφ : Real.log 2 ≤ Real.log ((φ : ℕ) : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast (hS φ φ.property).two_le)
    have low : (k : ℝ) ^ 2 * Real.log 2 ≤ Lg (a k) := by
      refine le_trans ?_ (term_le_Lg (a k) φ)
      rw [fast]
      push_cast
      exact mul_le_mul_of_nonneg_left lφ (sq_nonneg _)
    have h1 : c * ((k : ℝ) ^ 2 * Real.log 2) ≤ c * Lg (a k) := mul_le_mul_of_nonneg_left low hc.le
    have h2 : (k : ℝ) * (Γ + Real.log ((P : ℕ) : ℝ) + 1) ≤ k * (k * (c * Real.log 2)) :=
      mul_le_mul_of_nonneg_left k2 (by linarith)
    nlinarith
  · -- (iii): no finite union of translated rays contains a tail of the sequence
    have un : u ≠ 0 := by omega
    have bn : b i ≠ 0 := by have := hb i; omega
    have split (ℓ : S) : a k ℓ = u.factorization ℓ + j * (b i).factorization ℓ := by
      rw [← fac ℓ, eq, Nat.factorization_mul un (pow_ne_zero _ bn), Nat.factorization_pow]
      simp
    have small (ℓ : S) : (u.factorization ℓ : ℝ) ≤ Γ :=
      le_trans (by exact_mod_cast (Nat.factorization_lt _ un).le) uΓ
    have hP : (k : ℝ) = u.factorization P + j * (b i).factorization P := by
      have := split P
      rw [slow] at this
      exact_mod_cast this
    have hφ : (k : ℝ) ^ 2 = u.factorization φ + j * (b i).factorization φ := by
      have := split φ
      rw [fast] at this
      exact_mod_cast this
    have bP : 1 ≤ (b i).factorization P := by
      by_contra z
      have z' : (b i).factorization P = 0 := by omega
      rw [z', Nat.cast_zero, mul_zero, add_zero] at hP
      have := small P
      linarith
    have jk : (j : ℝ) ≤ k := by
      rw [hP]
      have h1 : (j : ℝ) * 1 ≤ j * (b i).factorization P :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast bP) (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) ≤ u.factorization P := Nat.cast_nonneg _
      linarith
    have bV : ((b i).factorization φ : ℝ) ≤ V := by
      exact_mod_cast Finset.single_le_sum (f := fun i => (b i).factorization φ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : (j : ℝ) * (b i).factorization φ ≤ k * V :=
      mul_le_mul jk bV (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h4 := small φ
    nlinarith

/-! ### `(1 - X - Y - XZ)⁻¹` -/

section Example
variable {x y z : S}

/-- The exponents of `X`, `Y`, `XZ`. -/
def stepsA (x y z : S) : Fin 3 → S →₀ ℕ :=
  ![Finsupp.single x 1, Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single z 1]

/-- The exponents of `X`, `XY`, `XZ`. -/
def stepsB (x y z : S) : Fin 3 → S →₀ ℕ :=
  ![Finsupp.single x 1, Finsupp.single x 1 + Finsupp.single y 1,
    Finsupp.single x 1 + Finsupp.single z 1]

theorem polyA : (1 - X x - X y - X x * X z : MvPolynomial S K) =
    1 - ∑ i, monomial (stepsA x y z i) (1 : K) := by
  have h : (X x * X z : MvPolynomial S K) =
      monomial (Finsupp.single x 1 + Finsupp.single z 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [Fin.sum_univ_three, h]
  simp only [stepsA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← sub_sub, ← sub_sub]
  rfl

theorem polyB : (1 - X x - X x * X y - X x * X z : MvPolynomial S K) =
    1 - ∑ i, monomial (stepsB x y z i) (1 : K) := by
  have h (w : S) : (X x * X w : MvPolynomial S K) =
      monomial (Finsupp.single x 1 + Finsupp.single w 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [Fin.sum_univ_three, h, h]
  simp only [stepsB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← sub_sub, ← sub_sub]
  rfl

theorem single_ne (w : S) : Finsupp.single w 1 ≠ (0 : S →₀ ℕ) := by simp

theorem stepsA_ne (i : Fin 3) : stepsA x y z i ≠ 0 := by
  have h (w : S) : Finsupp.single x 1 + Finsupp.single w 1 ≠ (0 : S →₀ ℕ) := fun e =>
    single_ne x (add_eq_zero.mp e).1
  fin_cases i
  · exact single_ne x
  · exact single_ne y
  · exact h z

theorem stepsB_ne (i : Fin 3) : stepsB x y z i ≠ 0 := by
  have h (w : S) : Finsupp.single x 1 + Finsupp.single w 1 ≠ (0 : S →₀ ℕ) := fun e =>
    single_ne x (add_eq_zero.mp e).1
  fin_cases i
  · exact single_ne x
  · exact h y
  · exact h z

theorem closureA (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y ∨ ℓ = z)
    (a : S →₀ ℕ) : a ∈ AddSubmonoid.closure (Set.range (stepsA x y z)) ↔ a z ≤ a x := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      fin_cases i <;> simp [stepsA, xy, xz, xz.symm, yz.symm]
    | zero => simp
    | add a b _ _ ha hb =>
      rw [Finsupp.add_apply, Finsupp.add_apply]
      exact add_le_add ha hb
  · intro h
    have eq : a = (a x - a z) • stepsA x y z 0 + a y • stepsA x y z 1 + a z • stepsA x y z 2 := by
      ext ℓ
      rcases all ℓ with rfl | rfl | rfl <;>
        simp [stepsA, xy, xy.symm, xz, xz.symm, yz, yz.symm, h]
    rw [eq]
    exact add_mem (add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 0)) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 1)) _))
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 2)) _)

theorem closureB (xy : x ≠ y) (xz : x ≠ z) (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y ∨ ℓ = z)
    {a : S →₀ ℕ} (h : a ∈ AddSubmonoid.closure (Set.range (stepsB x y z))) (ℓ : S) :
    a ℓ ≤ a x := by
  induction h using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rcases all ℓ with rfl | rfl | rfl <;> fin_cases i <;>
      simp [stepsB, Finsupp.single_apply, xy, xy.symm, xz, xz.symm] <;> split_ifs <;> simp
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Finsupp.add_apply, Finsupp.add_apply]
    exact add_le_add ha hb

/-- **The first example after Theorem 2.8.** Let `S = {x, y, z}` consist of three distinct primes and
let `B = (1 - X - Y - XZ)⁻¹`, with `X, Y, Z` the variables of `x, y, z`.
(1) The support consists of all `(a, b, j)` with `0 ≤ j ≤ a`.
(2) It contains the entire `XY` face, and there is no strict cover (hypothesis of Theorem 6.3).
(3) Theorem 2.8 does not apply: for each distinguished prime `p` and each second prime `q` of the
face, its support condition fails for all `c > 0`, `C ≥ 1` and all finite families of bases.
(4) The only limiting direction with no share of `x` is that of `y`, so the trace at `x` is finite
and Theorem 9.2 applies. -/
theorem face_example (hS : PrimeSet S) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y ∨ ℓ = z) (B : RowRing S)
    (hB : ((1 - X x - X y - X x * X z : MvPolynomial S K) : RowRing S) * B = 1)
    (Θ : Option Label) :
    -- (1)
    (∀ a : S →₀ ℕ, MvPowerSeries.coeff a B ≠ 0 ↔ a z ≤ a x) ∧
    -- (2)
    (∀ m n : ℕ, (x : ℕ) ^ m * (y : ℕ) ^ n ∈ listSupport (oneSymbol Θ B)) ∧
    (¬ ∃ (k : ℕ) (b : Fin k → S → ℝ), (∀ i ℓ, 0 ≤ b i ℓ) ∧ (∀ i, ∑ ℓ, b i ℓ ≤ 1) ∧
      ∑ i, (1 - ∑ ℓ, b i ℓ) < 1 ∧
      ∀ v ∈ limitingSupport (oneSymbol Θ B), ∃ i, ∀ ℓ, b i ℓ ≤ v ℓ) ∧
    -- (3)
    (∀ p q : S, p ≠ q → ¬ ∃ (c Γ : ℝ) (k : ℕ) (b : Fin k → ℕ), 0 < c ∧ 1 ≤ Γ ∧ (∀ i, 1 < b i) ∧
      ∀ s ∈ listSupport (oneSymbol Θ B),
        (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) ∨
        ∃ (i : Fin k) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) ∧
    -- (4)
    trace (oneSymbol Θ B) x = {fun ℓ => if ℓ = y then 1 else 0} := by
  rw [polyA] at hB
  have supp : ∀ a : S →₀ ℕ, MvPowerSeries.coeff a B ≠ 0 ↔ a z ≤ a x := by
    intro a
    obtain ⟨n, hn, iff⟩ := coeff_inverse stepsA_ne hB a
    rw [hn, Nat.cast_ne_zero, iff, closureA xy xz yz all]
  have mem (a : S →₀ ℕ) (h : a z ≤ a x) : index S a ∈ listSupport (oneSymbol Θ B) :=
    mem_oneSymbol.mpr ⟨a, (supp a).mpr h, rfl⟩
  have full : ∀ m n : ℕ, (x : ℕ) ^ m * (y : ℕ) ^ n ∈ listSupport (oneSymbol Θ B) := by
    intro m n
    have := mem (Finsupp.single x m + Finsupp.single y n)
      (by simp [Finsupp.single_apply, xz, yz])
    rwa [indexAdd, index_single, index_single] at this
  have reg : ∀ i j, RegularOperator S (oneSymbol Θ B i j) := fun _ _ =>
    regular_inverse stepsA_ne hB
  refine ⟨supp, full, ?_, ?_, ?_⟩
  · rintro ⟨k, b, hb, hb₁, strict, cover⟩
    exact noface hS _ xy full b hb hb₁ strict cover
  · rintro p q pq ⟨c, Γ, k, b, hc, hΓ, hb, cond⟩
    obtain ⟨r, pr, qr⟩ : ∃ r : S, p ≠ r ∧ q ≠ r := by
      rcases all p with rfl | rfl | rfl <;> rcases all q with rfl | rfl | rfl <;>
        first
        | exact absurd rfl pq
        | exact ⟨x, Ne.symm (by assumption), Ne.symm (by assumption)⟩
        | exact ⟨z, by assumption, by assumption⟩
        | exact ⟨y, by assumption, Ne.symm (by assumption)⟩
        | exact ⟨y, Ne.symm (by assumption), by assumption⟩
    by_cases py : p = y
    · -- the sequence (k², k, k²)
      let a : ℕ → S →₀ ℕ := fun k =>
        Finsupp.equivFunOnFinite.symm fun ℓ => if ℓ = y then k else k ^ 2
      have val (k : ℕ) (ℓ : S) : a k ℓ = if ℓ = y then k else k ^ 2 := rfl
      refine not_face hS (φ := x) pq pr qr _ a (fun k => by rw [val, ite_eq_left py])
        (fun k => by rw [val, ite_eq_right xy]) (fun k => ?_)
        (fun k => mem _ (by rw [val, val, ite_eq_right yz.symm, ite_eq_right xy])) hc hΓ b hb cond
      rw [val]
      split_ifs
      · exact le_rfl
      · nlinarith [Nat.zero_le k, sq_nonneg (k - 1 : ℤ), Nat.le_mul_self k]
    · -- the sequence (k, k², k)
      let a : ℕ → S →₀ ℕ := fun k =>
        Finsupp.equivFunOnFinite.symm fun ℓ => if ℓ = y then k ^ 2 else k
      have val (k : ℕ) (ℓ : S) : a k ℓ = if ℓ = y then k ^ 2 else k := rfl
      refine not_face hS (φ := y) pq pr qr _ a (fun k => by rw [val, ite_eq_right py])
        (fun k => by rw [val, ite_eq_left rfl]) (fun k => ?_)
        (fun k => mem _ (by rw [val, val, ite_eq_right yz.symm, ite_eq_right xy])) hc hΓ b hb cond
      rw [val]
      split_ifs
      · nlinarith [Nat.zero_le k, sq_nonneg (k - 1 : ℤ), Nat.le_mul_self k]
      · exact le_rfl
  · -- the trace at the prime of `X`
    have point : Fam.xvec S (index S (Finsupp.single y 1)) = fun ℓ => if ℓ = y then 1 else 0 := by
      have ly : Real.log ((y : ℕ) : ℝ) ≠ 0 := (Fam.prime_pos (fun ℓ h => hS ℓ h) y).ne'
      funext ℓ
      rw [← Final.dil_eq_index, xvec_dil hS, Lg_single, Finsupp.single_apply]
      by_cases e : ℓ = y
      · rw [ite_eq_left e.symm, ite_eq_left e, e]
        field_simp
      · rw [ite_eq_right fun h => e h.symm, ite_eq_right e]
        simp
    apply Set.Subset.antisymm
    · have sub := trace_sub hS (oneSymbol Θ B) reg x.property (ι := Unit)
        (fun _ => Finsupp.single y 1) (fun _ => single_ne y)
        (fun _ => by simp [xy.symm]) (C := 1) le_rfl ?_
      · refine sub.trans ?_
        rintro _ ⟨_, rfl⟩
        exact point
      · intro i j a ha
        have h := (supp a).mp ha
        refine Or.inr ⟨(), a y, Finsupp.single z (a z), ?_, ?_⟩
        · ext ℓ
          rcases all ℓ with rfl | rfl | rfl <;>
            simp [xy, xy.symm, xz, xz.symm, yz, yz.symm]
        · have e : size (Finsupp.single z (a z)) = a z := by simp [size, Finsupp.single_apply]
          rw [e]
          have : (a z : ℝ) ≤ a x := by exact_mod_cast h
          change (a z : ℝ) ≤ 1 * (1 + (a x : ℝ))
          linarith
    · rintro _ rfl
      rw [← point]
      refine mem_trace_of_ray hS _ x.property (Finsupp.single y 1) (single_ne y)
        (by simp [xy.symm]) ?_
      refine Set.infinite_univ.mono fun m _ => ?_
      refine ⟨(), ⟨Θ, Finset.mem_singleton_self Θ⟩, (supp _).mpr ?_⟩
      simp [xy.symm, yz]

/-- **The second example after Theorem 2.8.** Let `S = {x, y, z}` consist of three distinct primes and
let `B = (1 - X - XY - XZ)⁻¹`. There is `c > 0` with `ν_x(s) log x ≥ c log s` for every supported
dilation `s`, so condition (ii) of Theorem 2.8 holds with distinguished prime `x`; and the single
region `v ≥ c e_x`, of cost `1 - c < 1`, contains every limiting direction, so Theorem 6.3 applies
too. -/
theorem face_example_share (hS : PrimeSet S) (xy : x ≠ y) (xz : x ≠ z)
    (all : ∀ ℓ : S, ℓ = x ∨ ℓ = y ∨ ℓ = z) (B : RowRing S)
    (hB : ((1 - X x - X x * X y - X x * X z : MvPolynomial S K) : RowRing S) * B = 1)
    (Θ : Option Label) :
    ∃ c : ℝ, 0 < c ∧
      (∀ s ∈ listSupport (oneSymbol Θ B),
        c * Real.log s ≤ (s.factorization x : ℝ) * Real.log ((x : ℕ) : ℝ)) ∧
      ∃ b : S → ℝ, (∀ ℓ, 0 ≤ b ℓ) ∧ ∑ ℓ, b ℓ ≤ 1 ∧ 1 - ∑ ℓ, b ℓ < 1 ∧
        ∀ v ∈ limitingSupport (oneSymbol Θ B), ∀ ℓ, b ℓ ≤ v ℓ := by
  rw [polyB] at hB
  have lx : 0 < Real.log ((x : ℕ) : ℝ) := Fam.prime_pos (fun ℓ h => hS ℓ h) x
  have xle : Real.log ((x : ℕ) : ℝ) ≤ Lsum S :=
    Finset.single_le_sum (f := fun ℓ : S => Real.log ((ℓ : ℕ) : ℝ)) (fun ℓ _ => log_nonneg' ℓ)
      (Finset.mem_univ x)
  have pos : 0 < Lsum S := lx.trans_le xle
  let c : ℝ := Real.log ((x : ℕ) : ℝ) / Lsum S
  have c0 : 0 < c := div_pos lx pos
  have c1 : c ≤ 1 := (div_le_one pos).mpr xle
  have share : ∀ s ∈ listSupport (oneSymbol Θ B),
      c * Real.log s ≤ (s.factorization x : ℝ) * Real.log ((x : ℕ) : ℝ) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_oneSymbol.mp hs
    obtain ⟨n, hn, iff⟩ := coeff_inverse stepsB_ne hB a
    have mem := iff.mp (by rw [hn] at ha; exact_mod_cast ha)
    rw [indexFactor hS, log_index hS]
    have le : Lg a ≤ a x * Lsum S := by
      rw [Lsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast closureB xy xz all mem ℓ) (log_nonneg' ℓ)
    calc c * Lg a ≤ c * (a x * Lsum S) := mul_le_mul_of_nonneg_left le c0.le
      _ = a x * Real.log ((x : ℕ) : ℝ) := by
        simp only [c]
        field_simp
  refine ⟨c, c0, share, Pi.single x c, fun ℓ => single_nonneg_apply x c0.le ℓ, ?_, ?_, ?_⟩
  · simpa using c1
  · simpa using c0
  · intro v hv ℓ
    have low := (Scope.trace_common (oneSymbol Θ B) x.property (Γ := 0) c0
      (fun s hs => by rw [sub_zero]; exact share s hs)).1 v hv
    by_cases e : ℓ = x
    · subst e
      simpa using low
    · rw [Pi.single_eq_of_ne e]
      exact (limiting_simplex hS _ hv).1 ℓ

end Example

end CandidateI.Printed
