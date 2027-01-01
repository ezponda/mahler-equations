import ArticleOne.BSplitOrder

/-!
# Principle 5.9 (`simelim`): simultaneous elimination

Article I, Section 5 (`elimination.tex`, lines 1 to 41). Let `Y` have length `a`, let `X_1, …, X_k` be
disjoint blocks of length `r > 0`, `k = 2(a + r)`. For polynomials `P_i ∈ K[z, Y, X_i]` of positive
degree in `X_i`, of degree at most `d` in `(Y, X_i)` and at most `h` in `z`, there are nonzero `D(z, Y)`
and `B(z, Z_2, …, Z_k)` with `D(z, Y) B(z, X_2 - X_1, …, X_k - X_1) ∈ (P_1, …, P_k)`. With
`L = r(k - 1)` and `l = 2kL²d³` the degrees in `z` are at most `klh` and the others at most `kld`.

The development proves this for polynomials written with coefficients in `K[z][Y]`, after evaluation in
any commutative `K`-algebra (`I6B.Elim.simultaneous`). Here it is stated in the polynomial ring
`K[z][Y, X_1, …, X_k]`. A polynomial in `z` and other variables is a polynomial over `K[z]`; its degree
in `z` is the largest degree of its coefficients.
-/

set_option autoImplicit false

open ArticleI MvPolynomial I6B.Elim
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Elimination

variable {a r k d h : ℕ}

/-- The `Y`-part and the `X`-part of an exponent. -/
abbrev parts : (Fin a ⊕ Fin r →₀ ℕ) ≃ (Fin a →₀ ℕ) × (Fin r →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp

theorem degree_parts (m : Fin a ⊕ Fin r →₀ ℕ) :
    Finsupp.degree m = Finsupp.degree (parts m).1 + Finsupp.degree (parts m).2 := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  rfl

/-- A polynomial in `(Y, X)` as a polynomial in `X` with coefficients in `K[z][Y]`. -/
def split (P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) : MvPolynomial (Fin r) (Common a) :=
  ∑ m ∈ P.support, monomial (parts m).2 (monomial (parts m).1 (P.coeff m))

theorem coeff_split (P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) (s : Fin r →₀ ℕ)
    (t : Fin a →₀ ℕ) : ((split P).coeff s).coeff t = P.coeff (parts.symm (t, s)) := by
  rw [split, coeff_sum, coeff_sum, Finset.sum_eq_single (parts.symm (t, s))]
  · rw [Equiv.apply_symm_apply, coeff_monomial, ite_eq_left rfl, coeff_monomial, ite_eq_left rfl]
  · intro m _ ne
    rw [coeff_monomial]
    split_ifs with e
    · rw [coeff_monomial, ite_eq_right]
      intro e'
      exact ne ((Equiv.eq_symm_apply _).mpr (Prod.ext e' e))
    · rfl
  · intro e
    rw [notMem_support_iff.mp e, monomial_zero, monomial_zero]
    rfl

/-- `P` has degree at most `d`, and degree at most `h` in `z`. -/
def Bounded {τ : Type} (h d : ℕ) (P : MvPolynomial τ (Polynomial K)) : Prop :=
  P.totalDegree ≤ d ∧ ∀ m, (P.coeff m).natDegree ≤ h

theorem split_good {P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)} (hP : Bounded h d P)
    (s : Fin r →₀ ℕ) : Good h d ((split P).coeff s) := by
  refine ⟨Finset.sup_le fun t ht => ?_, fun t => by rw [coeff_split]; exact hP.2 _⟩
  rw [mem_support_iff, coeff_split] at ht
  have le := (le_totalDegree (mem_support_iff.mpr ht)).trans hP.1
  change Finsupp.degree _ ≤ d at le
  rw [degree_parts, Equiv.apply_symm_apply] at le
  exact (Nat.le_add_right _ _).trans le

theorem split_degree {P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)} (hP : Bounded h d P) :
    (split P).totalDegree ≤ d := by
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨t, ht⟩ := (ne_zero_iff (p := (split P).coeff s)).mp (mem_support_iff.mp hs)
  rw [coeff_split] at ht
  have le := (le_totalDegree (mem_support_iff.mpr ht)).trans hP.1
  change Finsupp.degree _ ≤ d at le
  rw [degree_parts, Equiv.apply_symm_apply] at le
  exact (Nat.le_add_left _ _).trans le

/-- `P` has positive degree in the variables `X`. -/
def PositiveInX (P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) : Prop :=
  ∃ m ∈ P.support, ∃ j, m (Sum.inr j) ≠ 0

theorem split_positive {P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)} (hP : PositiveInX P) :
    0 < (split P).totalDegree := by
  obtain ⟨m, hm, j, hj⟩ := hP
  have mem : (parts m).2 ∈ (split P).support := by
    rw [mem_support_iff]
    intro z
    have := coeff_split P (parts m).2 (parts m).1
    rw [z, Prod.mk.eta, Equiv.symm_apply_apply] at this
    exact mem_support_iff.mp hm this.symm
  refine lt_of_lt_of_le ?_ (le_totalDegree mem)
  change 0 < Finsupp.degree _
  refine Nat.pos_of_ne_zero fun z => hj ?_
  have := DFunLike.congr_fun ((Finsupp.degree_eq_zero_iff _).mp z) j
  exact this

/-- Evaluation of the split polynomial. -/
theorem equation_split {A : Type} [CommRing A] [Algebra K A] (z : A) (y : Fin a → A) (x : Fin r → A)
    (P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) :
    equation z y x (split P) =
      eval₂ (Polynomial.aeval (R := K) z).toRingHom (Sum.elim y x) P := by
  rw [split, eval₂_eq', equation, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, ← mul_assoc]
  congr 1
  change eval₂Hom (Polynomial.aeval (R := K) z).toRingHom y (monomial _ _) = _
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem aeval_C_X {τ : Type} (p : Polynomial K) :
    Polynomial.aeval (C Polynomial.X : MvPolynomial τ (Polynomial K)) p = C p := by
  have := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom K (Polynomial K) (MvPolynomial τ (Polynomial K))) Polynomial.X p
  rw [Polynomial.aeval_X_left_apply] at this
  exact this

theorem eval_C_X {τ σ : Type} (y : σ → MvPolynomial τ (Polynomial K))
    (P : MvPolynomial σ (Polynomial K)) :
    eval₂ (Polynomial.aeval (R := K) (C Polynomial.X : MvPolynomial τ (Polynomial K))).toRingHom y P =
      aeval y P := by
  rw [aeval_def]
  congr 1
  exact RingHom.ext fun p => aeval_C_X p

theorem rename_eq {τ σ : Type} (f : σ → τ) (P : MvPolynomial σ (Polynomial K)) :
    rename f P = aeval (fun i => X (f i)) P := by
  have e : rename f = aeval fun i => (X (f i) : MvPolynomial τ (Polynomial K)) :=
    algHom_ext fun i => by rw [rename_X, aeval_X]
  rw [e]

/-- The polynomial `D(z, Y)` among the polynomials in all the variables. -/
theorem slow_eq {τ : Type} (D : Common a) :
    (rename Sum.inl D : MvPolynomial (Fin a ⊕ τ) (Polynomial K)) =
      applyCommon (C Polynomial.X) (fun i => X (Sum.inl i)) D := by
  rw [rename_eq, ← eval_C_X]
  rfl

/-- The polynomial `P_i(z, Y, X_i)` among the polynomials in all the variables. -/
theorem block_eq (i : Fin k) (P : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) :
    (rename (Sum.map id fun j => (i, j)) P : MvPolynomial (Fin a ⊕ Fin k × Fin r) (Polynomial K)) =
      equation (C Polynomial.X) (fun i => X (Sum.inl i)) (fun j => X (Sum.inr (i, j))) (split P) := by
  rw [equation_split, eval_C_X, rename_eq]
  refine congrArg (fun g => aeval g P) (funext fun s => ?_)
  cases s <;> rfl

/-- Renaming the variables before a substitution. -/
theorem substitute_rename {τ σ ρ : Type} (f : σ → τ) (g : τ → MvPolynomial ρ (Polynomial K))
    (B : MvPolynomial σ (Polynomial K)) :
    aeval g (rename f B) =
      eval₂ (Polynomial.aeval (R := K) (C Polynomial.X : MvPolynomial ρ (Polynomial K))).toRingHom
        (fun i => g (f i)) B := by
  rw [eval_C_X, aeval_rename]
  rfl

/-- Bounds are unchanged by a bijection of the variables. -/
theorem bounded_rename {τ σ : Type} (e : σ ≃ τ) {P : MvPolynomial σ (Polynomial K)}
    (hP : Bounded h d P) : Bounded h d (rename e P) := by
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, fun m => ?_⟩
  have : m = Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [this, coeff_rename_mapDomain _ e.injective]
  exact hP.2 _

/-- The differences `Z_i = X_i - X_1`, indexed by the entries of a block and the blocks `i ≠ 1`. -/
abbrev Differences (r k : ℕ) (first : Fin k) := Fin r × {i : Fin k // i ≠ first}

theorem length_le (hk : k = 2 * (a + r)) (hr : 0 < r) (hd : 0 < d) :
    ell r k d ≤ k * ell r k d * d :=
  (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ hd)

/-- **Principle 5.9 (`simelim`).** The block of index `first` is the printed `X_1`; `D` is a polynomial in
`Y` over `K[z]`, `B` a polynomial in the differences over `K[z]`. Uses: none. -/
theorem simultaneous_elimination (hr : 0 < r) (hk : k = 2 * (a + r)) (first : Fin k)
    (P : Fin k → MvPolynomial (Fin a ⊕ Fin r) (Polynomial K))
    (positive : ∀ i, PositiveInX (P i)) (bounded : ∀ i, Bounded h d (P i)) :
    let l := 2 * k * (r * (k - 1)) ^ 2 * d ^ 3
    ∃ (D : MvPolynomial (Fin a) (Polynomial K))
      (B : MvPolynomial (Differences r k first) (Polynomial K)),
      D ≠ 0 ∧ B ≠ 0 ∧ Bounded (k * l * h) (k * l * d) D ∧ Bounded (k * l * h) (k * l * d) B ∧
      rename Sum.inl D *
          aeval (fun t => X (Sum.inr (t.2.val, t.1)) - X (Sum.inr (first, t.1))) B ∈
        (Ideal.span (Set.range fun i => rename (Sum.map id fun j => (i, j)) (P i)) :
          Ideal (MvPolynomial (Fin a ⊕ Fin k × Fin r) (Polynomial K))) := by
  intro l
  let A := MvPolynomial (Fin a ⊕ Fin k × Fin r) (Polynomial K)
  let z : A := C Polynomial.X
  let y : Fin a → A := fun i => X (Sum.inl i)
  let x : Fin k → Fin r → A := fun i j => X (Sum.inr (i, j))
  have pos (i) := split_positive (positive i)
  have hd : 0 < d := (pos first).trans_le (split_degree (bounded first))
  obtain ⟨D, B, D0, B0, hD, hB, mem⟩ := simultaneous (fun i => split (P i)) hr hk
    ⟨fun i => ⟨pos i, split_degree (bounded i)⟩, fun i s _ => split_good (bounded i) s⟩ first z y x
  let e := (splitIndex r first).symm
  refine ⟨D, rename e B, D0, fun h0 => B0 (rename_injective _ e.injective (h0.trans (map_zero _).symm)),
    ⟨hD.1, hD.2⟩, bounded_rename e ⟨hB.1.trans (length_le hk hr hd), hB.2⟩, ?_⟩
  rw [slow_eq, funext fun i => block_eq i (P i)]
  refine (congrArg (fun q : A => applyCommon z y D * q ∈
    Ideal.span (Set.range fun i => equation z y (x i) (split (P i)))) (substitute_rename e
      (fun t : Differences r k first => X (Sum.inr (t.2.val, t.1)) - X (Sum.inr (first, t.1))) B)).mpr ?_
  exact mem

end CandidateI.Printed.Elimination
