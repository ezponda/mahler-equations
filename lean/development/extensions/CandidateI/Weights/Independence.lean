import CandidateI.Weights.Products
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic

/-!
# Corollary 16.10 (`valrotations`): product cells and independence modulo periodic functions

* `perPos F`: the periodic functions on the positive integers.
* `exists_point`: every product cell contains integers whose valuations at the primes with the zero
  cell are as large as we like (Chinese remainder theorem).
* `move`: multiplication by suitable powers of the primes with the zero cell does not change the
  residue modulo a given `R`; so the free exponents take infinitely many values, independently.
* `cellIndex S L M E`: the pairs `(Γ, γ)` with `0 ≠ γ ∈ E` and `supp γ ⊆ F(Γ)`.
* `bas_independent`: the functions `1_Γ y^γ`, `(Γ, γ)` in the index set, are linearly independent
  modulo periodic functions. This is the use of the periodicity test (Lemma 15.2) in the proof.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI

variable {S : Alphabet}

/-- Periodic functions on the positive integers. -/
def perPos (F : Type*) [Field F] : Submodule F (ℕ+ → F) where
  carrier := {f | ∃ T : ℕ, 0 < T ∧ ∀ n m : ℕ+, (n : ℕ) ≡ m [MOD T] → f n = f m}
  zero_mem' := ⟨1, one_pos, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨T, hT, hf⟩ ⟨U, hU, hg⟩
    refine ⟨T * U, Nat.mul_pos hT hU, fun n m h => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, hf n m (h.of_dvd (dvd_mul_right _ _)),
      hg n m (h.of_dvd (dvd_mul_left _ _))]
  smul_mem' := by
    rintro c f ⟨T, hT, hf⟩
    exact ⟨T, hT, fun n m h => by rw [Pi.smul_apply, Pi.smul_apply, hf n m h]⟩

/-- A product cell is a union of residue classes modulo `LM`. -/
theorem same_cells (hS : PrimeSet S) {L M : ℕ} (hM : M ≠ 0) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : n ≡ m [MOD L * M]) :
    (∀ p : S, cell p (L.factorization p) ((p : ℕ) ^ M.factorization p) n =
      cell p (L.factorization p) ((p : ℕ) ^ M.factorization p) m) ∧
      n % rest S M = m % rest S M := by
  refine ⟨fun p => cell_congr (hS p p.property) hn hm (h.of_dvd ?_),
    h.of_dvd ((rest_dvd hS hM).trans (dvd_mul_left _ _))⟩
  rw [pow_add]
  exact mul_dvd_mul (Nat.ordProj_dvd L p) (Nat.ordProj_dvd M p)

/-- The Chinese remainder theorem for product cells. -/
theorem exists_point (hS : PrimeSet S) {L M : ℕ} (hM : M ≠ 0) (κ : S → ℕ × ℕ)
    (hκ : ∀ p : S, κ p ∈ cells (L.factorization p) ((p : ℕ) ^ M.factorization p))
    {s : ℕ} (hs : s < rest S M) (A : S → ℕ) :
    ∃ n : ℕ+, (∀ p : S, cell p (L.factorization p) ((p : ℕ) ^ M.factorization p) n = κ p) ∧
      (n : ℕ) % rest S M = s ∧
      ∀ p : S, κ p = (L.factorization p, 0) → A p ≤ (n : ℕ).factorization p := by
  classical
  choose t ht0 ht using fun p : S => exists_cell (hS p p.property) (hκ p)
  let md : Option S → ℕ := fun o =>
    o.elim (rest S M) fun p => (p : ℕ) ^ (L.factorization p + M.factorization p + A p)
  let tg : Option S → ℕ := fun o =>
    o.elim s fun p => if κ p = (L.factorization p, 0) then 0 else t p
  have ne : ∀ o ∈ (univ : Finset (Option S)), md o ≠ 0 := by
    rintro (_ | p) _
    · exact (rest_pos hS hM).ne'
    · exact (pow_pos (hS p p.property).pos _).ne'
  have co : Set.Pairwise ((univ : Finset (Option S)) : Set (Option S))
      (Function.onFun Nat.Coprime md) := by
    rintro (_ | p) _ (_ | q) _ h
    · exact absurd rfl h
    · exact ((rest_coprime hS hM q.property).pow_left _).symm
    · exact (rest_coprime hS hM p.property).pow_left _
    · exact ((Nat.coprime_primes (hS p p.property) (hS q q.property)).2
        (fun e => h (congrArg some (Subtype.ext e)))).pow _ _
  let k := Nat.chineseRemainderOfFinset tg md univ ne co
  let P := ∏ o, md o
  have hP : 0 < P := Finset.prod_pos fun o ho => Nat.pos_of_ne_zero (ne o ho)
  have cong (o : Option S) : k.val + P ≡ tg o [MOD md o] := by
    have h1 : P ≡ 0 [MOD md o] := Nat.modEq_zero_iff_dvd.2 (Finset.dvd_prod_of_mem md (mem_univ o))
    exact (Nat.ModEq.add_left k.val h1).trans (k.property o (mem_univ o))
  have n0 : k.val + P ≠ 0 := by omega
  let n : ℕ+ := ⟨k.val + P, by omega⟩
  have high (p : S) (z : κ p = (L.factorization p, 0)) :
      L.factorization p + M.factorization p + A p ≤ (k.val + P).factorization p := by
    have h1 := cong (some p)
    change _ ≡ (if κ p = (L.factorization p, 0) then 0 else t p) [MOD _] at h1
    rw [ite_eq_left z] at h1
    exact ((hS p p.property).pow_dvd_iff_le_factorization n0).1 (Nat.modEq_zero_iff_dvd.1 h1)
  refine ⟨n, fun p => ?_, ?_, fun p z => ?_⟩
  · change cell p _ _ (k.val + P) = κ p
    by_cases z : κ p = (L.factorization p, 0)
    · have h1 := high p z
      have d : (p : ℕ) ^ L.factorization p * (p : ℕ) ^ M.factorization p ∣ k.val + P := by
        rw [← pow_add]
        exact ((hS p p.property).pow_dvd_iff_le_factorization n0).2 (by omega)
      have r := Nat.mod_eq_zero_of_dvd (Nat.dvd_div_of_mul_dvd d)
      rw [z]
      unfold cell
      rw [min_eq_right (by omega), r]
    · have h1 := cong (some p)
      change _ ≡ (if κ p = (L.factorization p, 0) then 0 else t p) [MOD _] at h1
      rw [ite_eq_right z] at h1
      rw [← ht p]
      refine cell_congr (hS p p.property) n0 (ht0 p) (h1.of_dvd ?_)
      exact pow_dvd_pow _ (Nat.le_add_right _ _)
  · have h1 : (k.val + P) % rest S M = s % rest S M := cong none
    rw [Nat.mod_eq_of_lt hs] at h1
    exact h1
  · have h1 := high p z
    change A p ≤ (k.val + P).factorization p
    omega

/-- Multiplication of `n` by `p^(φ(R') k)`, `R'` the part of `R` prime to `p`, does not change `n`
modulo `R`, if `ν_p(R) ≤ ν_p(n)`. -/
theorem move_one {p R n : ℕ} (hp : p.Prime) (hR : R ≠ 0)
    (h : R.factorization p ≤ n.factorization p) (k : ℕ) :
    n * p ^ ((R / p ^ R.factorization p).totient * k) ≡ n [MOD R] := by
  obtain ⟨x, hx⟩ : p ^ R.factorization p ∣ n := (pow_dvd_pow p h).trans (Nat.ordProj_dvd n p)
  have co : p.Coprime (R / p ^ R.factorization p) := Nat.coprime_ordCompl hp hR
  have one : p ^ ((R / p ^ R.factorization p).totient * k) ≡ 1 [MOD R / p ^ R.factorization p] := by
    have := (Nat.ModEq.pow_totient co).pow k
    rwa [← pow_mul, one_pow] at this
  have step := Nat.ModEq.mul_left' (p ^ R.factorization p) (Nat.ModEq.mul_left x one)
  rw [mul_one, Nat.ordProj_mul_ordCompl_eq_self, ← mul_assoc, ← hx] at step
  exact step

theorem move (hS : PrimeSet S) {R n : ℕ} (hR : R ≠ 0) (hn : n ≠ 0) (k : ℕ → ℕ)
    (hk : ∀ p ∈ S, k p ≠ 0 → R.factorization p ≤ n.factorization p) :
    n * ∏ p ∈ S, p ^ ((R / p ^ R.factorization p).totient * k p) ≡ n [MOD R] := by
  suffices H : ∀ T ⊆ S, n * ∏ p ∈ T, p ^ ((R / p ^ R.factorization p).totient * k p) ≡ n [MOD R] from
    H S subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; rw [prod_empty, mul_one]
  | @insert p T hp ih =>
    intro sub
    have hpS := sub (mem_insert_self p T)
    have hT : T ⊆ S := fun q hq => sub (mem_insert_of_mem hq)
    have ih := ih hT
    by_cases z : k p = 0
    · rw [prod_insert hp, z, mul_zero, pow_zero, one_mul]
      exact ih
    rw [prod_insert hp, mul_left_comm, mul_comm]
    refine (move_one (hS p hpS) hR ?_ (k p)).trans ih
    have pos : ∏ p ∈ T, p ^ ((R / p ^ R.factorization p).totient * k p) ≠ 0 :=
      (Finset.prod_pos fun q hq => pow_pos (hS q (hT hq)).pos _).ne'
    rw [Nat.factorization_mul hn pos, Finsupp.add_apply]
    exact (hk p hpS z).trans (Nat.le_add_right _ _)

/-- The pairs `(Γ, γ)`: `0 ≠ γ ∈ E`, a cell at each `p`, the zero cell where `γ_p ≠ 0`, and a residue
modulo `M_0`. -/
def cellIndex (S : Alphabet) (L M : ℕ) (E : Finset (S → ℕ)) :
    Finset (Σ _ : S → ℕ, (S → ℕ × ℕ) × ℕ) :=
  (E.filter fun γ => γ ≠ 0).sigma fun γ =>
    (Fintype.piFinset fun p : S =>
      if γ p = 0 then cells (L.factorization p) ((p : ℕ) ^ M.factorization p)
      else {(L.factorization p, 0)}) ×ˢ range (rest S M)

theorem mem_cellIndex (hS : PrimeSet S) {L M : ℕ} {E : Finset (S → ℕ)} {γ : S → ℕ} {κ : S → ℕ × ℕ}
    {s : ℕ} :
    (⟨γ, κ, s⟩ : Σ _ : S → ℕ, (S → ℕ × ℕ) × ℕ) ∈ cellIndex S L M E ↔ γ ∈ E ∧ γ ≠ 0 ∧
      (∀ p : S, κ p ∈ cells (L.factorization p) ((p : ℕ) ^ M.factorization p)) ∧
      (∀ p : S, γ p ≠ 0 → κ p = (L.factorization p, 0)) ∧ s < rest S M := by
  have one (p : S) : (κ p ∈ if γ p = 0 then
      cells (L.factorization p) ((p : ℕ) ^ M.factorization p) else {(L.factorization p, 0)}) ↔
      κ p ∈ cells (L.factorization p) ((p : ℕ) ^ M.factorization p) ∧
        (γ p ≠ 0 → κ p = (L.factorization p, 0)) := by
    by_cases z : γ p = 0
    · rw [ite_eq_left z]
      exact ⟨fun h => ⟨h, fun k => absurd z k⟩, fun h => h.1⟩
    · rw [ite_eq_right z, mem_singleton]
      exact ⟨fun h => ⟨h ▸ zero_mem_cells (hS p p.property) _ _, fun _ => h⟩, fun h => h.2 z⟩
  rw [cellIndex, mem_sigma, mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
  simp only [one, forall_and, and_assoc]

/-- The number of cells at `p`: `K_p = p^{e_p} + c_p φ(p^{e_p})`. -/
def cellCount (L M p : ℕ) : ℕ :=
  p ^ M.factorization p + L.factorization p * (p ^ M.factorization p).totient

theorem card_cellIndex (L M : ℕ) (E : Finset (S → ℕ)) :
    (cellIndex S L M E).card =
      rest S M * ∑ γ ∈ E with γ ≠ 0, ∏ p : S with γ p = 0, cellCount L M p := by
  classical
  rw [cellIndex, card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [card_product, Fintype.card_piFinset, card_range, mul_comm, Finset.prod_filter]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases z : γ p = 0
  · rw [ite_eq_left z, ite_eq_left z, card_cells, cellCount]
  · rw [ite_eq_right z, ite_eq_right z, card_singleton]

section Independence
variable {F : Type*} [Field F]

/-- Without free exponents the function is periodic. -/
theorem bas_zero_mem (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0) (κ : S → ℕ × ℕ)
    (s : ℕ) : bas S F L M κ 0 s ∈ perPos F := by
  refine ⟨L * M, Nat.mul_pos (Nat.pos_of_ne_zero hL) (Nat.pos_of_ne_zero hM), fun n m h => ?_⟩
  obtain ⟨h1, h2⟩ := same_cells hS hM n.ne_zero m.ne_zero h
  rw [bas_apply, bas_apply]
  simp only [h1, h2, Pi.zero_apply, pow_zero]

/-- The functions `1_Γ y^γ`, `0 ≠ γ ∈ E`, `supp γ ⊆ F(Γ)`, are independent modulo periodic
functions. -/
theorem bas_independent [CharZero F] (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0)
    (E : Finset (S → ℕ)) :
    LinearIndependent F fun x : cellIndex S L M E =>
      (perPos F).mkQ (bas S F L M x.1.2.1 x.1.1 x.1.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha x₀
  obtain ⟨⟨γ₀, κ₀, s₀⟩, hx₀⟩ := x₀
  obtain ⟨-, γ0, hκ₀, hγ₀, hs₀⟩ := (mem_cellIndex hS).1 hx₀
  let f : ℕ+ → F := ∑ x : cellIndex S L M E, a x • bas S F L M x.1.2.1 x.1.1 x.1.2.2
  have per : f ∈ perPos F := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← ha, map_sum]
    exact Finset.sum_congr rfl fun x _ => map_smul _ _ _
  obtain ⟨T, hT, hf⟩ := per
  have hR : L * M * T ≠ 0 := mul_ne_zero (mul_ne_zero hL hM) hT.ne'
  obtain ⟨n, n1, n2, n3⟩ := exists_point hS hM κ₀ hκ₀ hs₀ fun p => (L * M * T).factorization p
  let h : ℕ → ℕ := fun p => (L * M * T / p ^ (L * M * T).factorization p).totient
  have hh (p : ℕ) : 0 < h p := Nat.totient_pos.2 (Nat.ordCompl_pos p hR)
  -- the points of the product cell with prescribed free exponents
  let ex : (S → ℕ) → ℕ → ℕ := fun k p =>
    if hp : p ∈ S then (if κ₀ ⟨p, hp⟩ = (L.factorization p, 0) then k ⟨p, hp⟩ else 0) else 0
  have ex_eq (k : S → ℕ) (p : S) (z : κ₀ p = (L.factorization p, 0)) : ex k p = k p := by
    simp only [ex]
    rw [dite_eq_left p.property]
    exact ite_eq_left z
  let N : (S → ℕ) → ℕ := fun k => (n : ℕ) * ∏ p ∈ S, p ^ (h p * ex k p)
  have N0 (k : S → ℕ) : N k ≠ 0 := mul_ne_zero n.ne_zero (prod_pow_pos hS _).ne'
  have Nn (k : S → ℕ) : N k ≡ n [MOD L * M * T] := by
    refine move hS hR n.ne_zero (ex k) fun p hp hk => ?_
    refine n3 ⟨p, hp⟩ ?_
    by_contra z
    apply hk
    simp only [ex]
    rw [dite_eq_left hp]
    exact ite_eq_right z
  let pt : (S → ℕ) → ℕ+ := fun k => ⟨N k, Nat.pos_of_ne_zero (N0 k)⟩
  have pt_f (k : S → ℕ) : f (pt k) = f n := hf _ _ ((Nn k).of_dvd (dvd_mul_left _ _))
  have pt_cell (k : S → ℕ) : (∀ p : S, cell p (L.factorization p)
      ((p : ℕ) ^ M.factorization p) (pt k) = κ₀ p) ∧ (pt k : ℕ) % rest S M = s₀ := by
    obtain ⟨h1, h2⟩ := same_cells hS (L := L) hM (N0 k) n.ne_zero
      ((Nn k).of_dvd (dvd_mul_right _ _))
    exact ⟨fun p => (h1 p).trans (n1 p), h2.trans n2⟩
  have pt_val (k : S → ℕ) (p : S) (z : κ₀ p = (L.factorization p, 0)) :
      (pt k : ℕ).factorization p = (n : ℕ).factorization p + h p * k p := by
    change (N k).factorization p = _
    rw [Nat.factorization_mul n.ne_zero (prod_pow_pos hS _).ne', Finsupp.add_apply,
      fac_prod hS (fun p => h p * ex k p), ite_eq_left p.property, ex_eq k p z]
  -- the polynomial on the product cell
  let I := (univ : Finset (cellIndex S L M E)).filter fun x => x.1.2 = (κ₀, s₀)
  let Q : MvPolynomial S F :=
    ∑ x ∈ I, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm x.1.1) (a x)
  let Z : S → ℕ → F := fun p j =>
    (((n : ℕ).factorization p + h p * j : ℕ) : F) - (L.factorization p : F)
  have value (k : S → ℕ) : MvPolynomial.eval (fun p => Z p (k p)) Q = f n := by
    rw [← pt_f k]
    simp only [f, Q, I]
    rw [map_sum, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨⟨γ, κ, s⟩, hx⟩ := x
    obtain ⟨-, -, -, hγ, -⟩ := (mem_cellIndex hS).1 hx
    rw [Pi.smul_apply, smul_eq_mul, bas_apply]
    simp only [(pt_cell k).1, (pt_cell k).2]
    by_cases e : (κ, s) = (κ₀, s₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [ite_eq_left rfl, ite_eq_left ⟨fun _ => rfl, rfl⟩, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases g : γ p = 0
      · rw [Finsupp.coe_equivFunOnFinite_symm, g, pow_zero, pow_zero]
      · rw [Finsupp.coe_equivFunOnFinite_symm, pt_val k p (hγ p g)]
    · rw [ite_eq_right e, ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩
      exact e (Prod.ext (funext fun p => (h1 p).symm) h2.symm)
  have const : Q = MvPolynomial.C (f n) := by
    apply MvPolynomial.funext_set (fun p => Set.range (Z p))
    · intro p
      apply Set.infinite_range_of_injective
      intro i j e
      have e1 : (((n : ℕ).factorization p + h p * i : ℕ) : F) =
          (((n : ℕ).factorization p + h p * j : ℕ) : F) := sub_left_injective e
      have e2 := Nat.cast_injective e1
      exact Nat.eq_of_mul_eq_mul_left (hh p) (Nat.add_left_cancel e2)
    · intro y hy
      choose k hk using fun p => hy p (Set.mem_univ p)
      rw [MvPolynomial.eval_C, ← value k]
      exact congrArg (fun z => MvPolynomial.eval z Q) (funext fun p => (hk p).symm)
  -- its coefficient at `γ₀ ≠ 0`
  have co := congrArg
    (fun P : MvPolynomial S F => P.coeff (Finsupp.equivFunOnFinite.symm γ₀)) const
  beta_reduce at co
  have γne : (0 : S →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm γ₀ := by
    intro e
    apply γ0
    funext p
    have := DFunLike.congr_fun e p
    rw [Finsupp.coe_equivFunOnFinite_symm] at this
    exact this.symm
  rw [MvPolynomial.coeff_C, ite_eq_right γne] at co
  simp only [Q] at co
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨⟨γ₀, κ₀, s₀⟩, hx₀⟩] at co
  · rwa [MvPolynomial.coeff_monomial, ite_eq_left rfl] at co
  · rintro ⟨⟨γ, κ, s⟩, hx⟩ hI ne
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro e
    apply ne
    have e1 : γ = γ₀ := Finsupp.equivFunOnFinite.symm.injective e
    have e2 : (κ, s) = (κ₀, s₀) := (mem_filter.1 hI).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    subst e1
    rfl
  · intro bad
    have good : (⟨⟨γ₀, κ₀, s₀⟩, hx₀⟩ : cellIndex S L M E) ∈ I := by
      rw [mem_filter]
      exact ⟨mem_univ _, rfl⟩
    exact absurd good bad

/-- **The rank in Corollary 16.10**, before Theorem B: the dimension modulo periodic functions of the
span of the coefficient functions of `Φ_β(ζ z^m)`, `0 ≠ β ∈ E`, `m ∣ L`, `ζ^M = 1`. -/
theorem finrank_rot [CharZero F] (hS : PrimeSet S) {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0)
    (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) {ζ : F} (hζ : IsPrimitiveRoot ζ M)
    (E : Finset (S → ℕ)) (down : ∀ β ∈ E, ∀ γ ≤ β, γ ∈ E) :
    Module.finrank F (Submodule.span F ((perPos F).mkQ ''
      {f | ∃ β ∈ E, β ≠ 0 ∧ f ∈ rotSet S F L M β})) =
      rest S M * ∑ γ ∈ E with γ ≠ 0, ∏ p : S with γ p = 0, cellCount L M p := by
  classical
  have li := bas_independent (F := F) hS hL hM E
  have eq : Submodule.span F ((perPos F).mkQ ''
      {f | ∃ β ∈ E, β ≠ 0 ∧ f ∈ rotSet S F L M β}) =
      Submodule.span F (Set.range fun x : cellIndex S L M E =>
        (perPos F).mkQ (bas S F L M x.1.2.1 x.1.1 x.1.2.2)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, ⟨β, hβ, -, m, d, ζ', hζ', rfl⟩, rfl⟩
      have h1 := Submodule.mem_map_of_mem (f := (perPos F).mkQ)
        (rot_mem_span (F := F) hS hL hM hLS β d hζ')
      rw [Submodule.map_span] at h1
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨_, ⟨γ, hγ, κ, hκ, zero, s, hs, rfl⟩, rfl⟩
      by_cases z : γ = 0
      · subst z
        have := (Submodule.Quotient.mk_eq_zero _).2 (bas_zero_mem (F := F) hS hL hM κ s)
        rw [SetLike.mem_coe, Submodule.mkQ_apply, this]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span
          ⟨⟨⟨γ, κ, s⟩, (mem_cellIndex hS).2 ⟨down β hβ γ hγ, z, hκ, zero, hs⟩⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨γ, κ, s⟩, hx⟩, rfl⟩
      obtain ⟨hγ, γ0, hκ, zero, -⟩ := (mem_cellIndex hS).1 hx
      have h1 := Submodule.mem_map_of_mem (f := (perPos F).mkQ)
        (bas_mem_span (F := F) hS hL hM hLS hζ hκ zero s)
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono (Set.image_mono ?_) h1
      exact fun f hf => ⟨γ, hγ, γ0, hf⟩
  rw [eq, finrank_span_eq_card li, Fintype.card_coe, card_cellIndex]

end Independence

end
end CandidateI.Weights
