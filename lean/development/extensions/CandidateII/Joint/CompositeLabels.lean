import Core.Rank263

/-!
# Proposition 5.3: labels that share prime factors with the base

Article II, Proposition 5.3 (`core:labels`), stated for sets of labels, that is for sets of positive integers, as
printed. The stable development proves independence for the labels `m a`, with `(m, q) = 1` and `a` in a family of
divisors of powers of `q`; every positive integer is `m u(n)` with `u(n) = part q n`.

* `Admissible C t Λ`: the condition of (i) for one index, or that of (ii) for several.
* `values_independent`, `germs_independent`: independence of the values and of the germs.
* `labels_one_index`, `labels_one_index_simple`, `labels_several_indices`: parts (i) and (ii).
* `rank_at_all_positive_powers`: the last assertion. For a finite list of values at `α^n` with arbitrary `n > 0`,
  the rank and ideal formulas in (ii), and in (i) when `g_* = 1`.

Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Labels
open II105 II106 II249 II256 II258 II260 II261 II262 II263

section Numbers
variable {q : ℕ}

theorem split_label (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    0 < n / part q n ∧ Nat.Coprime (n / part q n) q ∧ n / part q n * part q n = n ∧
      0 < part q n ∧ ∃ k : ℕ, part q n ∣ q ^ k := by
  obtain ⟨m, hm, hc, e, d⟩ := II262.split hq hn
  have h0 : 0 < part q n := Nat.pos_of_ne_zero fun z => hn.ne' (by rw [e, z, mul_zero])
  have h1 : n / part q n = m := Nat.div_eq_of_eq_mul_left h0 e
  rw [h1]
  exact ⟨hm, hc, e.symm, h0, d⟩

theorem part_dvd (hq : 0 < q) {n : ℕ} (hn : 0 < n) : part q n ∣ n :=
  ⟨n / part q n, by rw [mul_comm]; exact (split_label hq hn).2.2.1.symm⟩

/-- Two numbers that are not divisible by `Q` and whose quotient is a power of `Q` agree. -/
theorem eq_of_quotient (hq : 2 ≤ q) {a b : ℕ} (ha : ¬ Q q ∣ a) (hb : ¬ Q q ∣ b) (r : ℤ)
    (e : (a : ℚ) = b * (Q q : ℚ) ^ r) : a = b := by
  have hQ : (Q q : ℚ) ≠ 0 := by
    have h1 : Q q ≠ 0 := by
      intro h
      have h2 := II249.base hq
      rw [h, zero_pow (II249.pg hq).ne'] at h2
      omega
    exact_mod_cast h1
  obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
  · exact II262.sep hq a b ha hb n (by exact_mod_cast e)
  · refine (II262.sep hq b a hb ha n ?_).symm
    have h1 : (b : ℚ) = a * (Q q : ℚ) ^ n := by
      rw [e, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hQ), mul_one]
    exact_mod_cast h1

/-- `g_* = 1` means `Q = q`. -/
theorem root_eq (hq : 2 ≤ q) (h : g q = 1) : Q q = q := by
  have h1 := II249.base hq
  rwa [h, pow_one] at h1

end Numbers

section Lists
variable {K L : Type} [Field K] [CharZero K] {l q : ℕ} {I : Type} {G : I → Type}

/-- The conditions of Proposition 5.3 on sets of labels `Λ_c`. The first case is (i): only one index `c` occurs, and
`u(n)/u(n') ∈ Q^ℤ` implies `u(n) = u(n')` for `n, n'` in `Λ_c`. The second is (ii): each `Ā_c` has a periodic root in
`C^×` and either has a free root at `1` or has only periodic nonzero roots (`II252.good`), and no label is divisible by
`q`. -/
def Admissible (C : Type) [Field C] (t : Data l q I G) (Λ : I → Set ℕ) : Prop :=
  (∃ c, (∀ i, i ≠ c → Λ i = ∅) ∧ ∀ n ∈ Λ c, ∀ n' ∈ Λ c, ∀ r : ℤ,
    (part q n : ℚ) = part q n' * (Q q : ℚ) ^ r → part q n = part q n') ∨
  ((∀ i, II252.good q (red C (t.A i))) ∧ ∀ i, ∀ n ∈ Λ i, ¬ q ∣ n)

/-- The pairs `(c, u(n))` with `n ∈ Λ_c`: the indices of the auxiliary data. -/
def Pair (q : ℕ) (Λ : I → Set ℕ) : Type :=
  {x : I × ℕ // 0 < x.2 ∧ (∃ k : ℕ, x.2 ∣ q ^ k) ∧ ∃ n ∈ Λ x.1, 0 < n ∧ part q n = x.2}

variable {Λ : I → Set ℕ}

def Pair.index (j : Pair q Λ) : I := j.val.1
def Pair.part (j : Pair q Λ) : ℕ := j.val.2

theorem Pair.pos (j : Pair q Λ) : 0 < j.part := j.property.1

variable [hp : Fact l.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C]

/-- The hypotheses (R1)-(R3) for the auxiliary data. -/
theorem tests_auxiliary (t : Data l q I G) (ht : tests C t) (hq : 2 ≤ q) (cq : q.Coprime l)
    (adm : Admissible C t Λ) : tests C (dilate t (Pair.index (q := q) (Λ := Λ)) (Pair.part (q := q) (Λ := Λ)) Pair.pos) := by
  refine tests53 t ht hq cq _ _ _ (fun j => j.property.2.1)
    (fun j b h1 h2 => Subtype.ext (Prod.ext h1 h2)) ?_
  rcases adm with ⟨c, empty, sep⟩ | ⟨good, nd⟩
  · left
    have hc (j : Pair q Λ) : j.index = c := by
      obtain ⟨n, hn, -⟩ := j.property.2.2
      by_contra hne
      have h1 : n ∈ Λ j.index := hn
      rw [empty _ hne] at h1
      exact h1
    refine ⟨fun j b => (hc j).trans (hc b).symm, fun j b r e => ?_⟩
    obtain ⟨n, hn, -, h1⟩ := j.property.2.2
    obtain ⟨n', hn', -, h2⟩ := b.property.2.2
    have h1' : II249.part q n = j.part := h1
    have h2' : II249.part q n' = b.part := h2
    have hn1 : n ∈ Λ c := hc j ▸ hn
    have hn2 : n' ∈ Λ c := hc b ▸ hn'
    rw [← h1', ← h2'] at e ⊢
    exact sep n hn1 n' hn2 r (by exact_mod_cast e)
  · right
    refine ⟨fun j => good _, fun j hd => ?_⟩
    obtain ⟨n, hn, h0, h1⟩ := j.property.2.2
    have h1' : II249.part q n = j.part := h1
    rw [← h1'] at hd
    exact nd _ n hn (hd.trans (part_dvd (by omega) h0))

variable {N : I → Set (K × K)}

/-- The coordinates with positive labels in `Λ_c`: block, input, label `n`, and derivatives `j, r, s`. -/
def Label (N : I → Set (K × K)) (G : I → Type) (Λ : I → Set ℕ) : Type :=
  {z : Coord G N // 0 < z.2.2.1 ∧ z.2.2.1 ∈ Λ z.1.1}

/-- The label `n` written as `m u(n)`. -/
def toIndex (hq : 0 < q) (z : Label N G Λ) : Idx q G N (Pair.index (q := q) (Λ := Λ)) :=
  ⟨⟨⟨⟨(z.val.1.1, part q z.val.2.2.1), (split_label hq z.property.1).2.2.2.1,
      (split_label hq z.property.1).2.2.2.2, _, z.property.2, z.property.1, rfl⟩, z.val.1.2⟩,
    (z.val.2.1, z.val.2.2.1 / part q z.val.2.2.1, z.val.2.2.2)⟩,
    (split_label hq z.property.1).1, (split_label hq z.property.1).2.1⟩

omit hp in
/-- The pivot condition for the data with the inputs `F(x^a)`, at the index `(c, a)`, is a condition on the weights at
the index `c` and the same node, at the points `α^(q^(H+i) n a)`. -/
theorem pivot_dilate (t : Data l q I G) (α : K) (H : ℕ) (b : Block (fun p : Pair q Λ => N p.index)) :
    pivot (dilate t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos) (fun p => N p.index) α H b ↔
      ∀ i : ℕ, ∃ d, vertex t b.1.index b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
        (weight t b.1.index b.2.val d).eval (α ^ (q ^ (H + i) * n * b.1.part)) ≠ 0 := by
  have hv (d : ℕ) : vertex (dilate t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos) b.1 b.2.val d ↔
      vertex t b.1.index b.2.val d := by
    refine ⟨fun ⟨h1, h2, f, h3, h4⟩ => ⟨h1, ?_, f, h3, fun e he hw => h4 e he ?_⟩, II260.vert t _ _ _ b.1 _ d⟩
    · rw [II259.wt] at h2
      exact (Polynomial.expand_ne_zero b.1.pos).mp h2
    · rw [II259.wt]
      exact (Polynomial.expand_ne_zero b.1.pos).mpr hw
  refine forall_congr' fun i => exists_congr fun d => and_congr (hv d) (forall_congr' fun n => ?_)
  rw [II259.wt, Polynomial.expand_eval, ← pow_mul]

omit [Field K] [CharZero K] in
theorem toIndex_injective (hq : 0 < q) :
    Function.Injective (toIndex (N := N) (G := G) (Λ := Λ) hq) := by
  rintro ⟨⟨⟨c, ⟨x, hx⟩⟩, g, n, j, r, s⟩, hn⟩ ⟨⟨⟨c', ⟨x', hx'⟩⟩, g', n', j', r', s'⟩, hn'⟩ e
  have e1 : c = c' := congrArg (fun z : Idx q G N (Pair.index (q := q) (Λ := Λ)) => z.val.1.1.val.1) e
  subst c'
  have e2 : part q n = part q n' :=
    congrArg (fun z : Idx q G N (Pair.index (q := q) (Λ := Λ)) => z.val.1.1.val.2) e
  have e3 : n / part q n = n' / part q n' :=
    congrArg (fun z : Idx q G N (Pair.index (q := q) (Λ := Λ)) => z.val.2.2.1) e
  have e4 : n = n' := by
    have h0 : 0 < n := hn.1
    have h0' : 0 < n' := hn'.1
    calc n = n / part q n * part q n := (split_label hq h0).2.2.1.symm
      _ = n' / part q n' * part q n' := by rw [e3, e2]
      _ = n' := (split_label hq h0').2.2.1
  subst n'
  have e5 : x = x' :=
    congrArg (fun z : Idx q G N (Pair.index (q := q) (Λ := Λ)) => z.val.1.2.val) e
  subst x'
  have e6 := eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val e)).2
  change (g, n / part q n, j, r, s) = (g', n / part q n, j', r', s') at e6
  simp only [Prod.mk.injEq] at e6
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ := e6
  rfl

/-- The value of the derivative `(j, r, s)` of a solution at `α^n`, for `z = (block, input, n, j, r, s)`. -/
def valueAt [Algebra K ℂ] (α : K) (F : ∀ b : Block N, G b.1 → Germ K) (z : Coord G N) : ℂ :=
  value α (F z.1 z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

variable [NormedField L] [NormedAlgebra ℚ_[l] L] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [IsAlgClosure ℚ_[l] L]

/-- Independence of the values at the labels of an admissible family of sets. `P` is the set of labels
for which the stipulated pivot condition is required. Uses: OpenAI library. -/
theorem values_independent [Algebra K ℂ] [∀ i, Nonempty (G i)] (hq : 2 ≤ q) (cq : Nat.Coprime q l)
    (t : Data l q I G) (ht : tests C t) (adm : Admissible C t Λ) (j : K →+* L)
    (nodes : ∀ b, ∀ x ∈ N b, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (lo : 0 < ‖algebraMap K ℂ α‖) (hi : ‖algebraMap K ℂ α‖ < 1)
    (P : ℕ → Prop) (piv : allPivot t N α P)
    (inc : ∀ c, ∀ n ∈ Λ c, 0 < n → ∀ m, 0 < m → Nat.Coprime m q → P (m * part q n)) :
    AlgebraicIndependent K (fun z : Label N G Λ => valueAt α F z.val) := by
  have H := II261.values (C := C) t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos N F j α hq cq
    (tests_auxiliary t ht hq cq adm) nodes eqF lo hi P piv (fun b m hm hc => by
      obtain ⟨n, hn, h0, h1⟩ := b.property.2.2
      have h2 := inc _ n hn h0 m hm hc
      rw [h1] at h2
      exact h2)
  have H' := H.comp (toIndex (by omega)) (toIndex_injective (by omega))
  have e : (fun z : Label N G Λ => valueAt α F z.val) =
      II261.raw Pair.index Pair.part N F α ∘ toIndex (q := q) (by omega) := by
    funext z
    change valueAt α F z.val = value α (F z.val.1 z.val.2.1)
      (z.val.2.2.1 / part q z.val.2.2.1 * part q z.val.2.2.1) z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2
    rw [(split_label (by omega) z.property.1).2.2.1]
    rfl
  rw [e]
  exact H'

/-- The germ of `(θ^j F^{[r,s]})(z^n)` in the fraction field of `ℂ⟦z⟧`. -/
def germAt [Algebra K ℂ] (F : ∀ b : Block N, G b.1 → Germ K) (z : Label N G Λ) :=
  II185.inc (PowerSeries.map (algebraMap K ℂ) (PowerSeries.expand z.val.2.2.1 z.property.1.ne'
    (obs (F z.val.1 z.val.2.1) z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2)))

/-- The functional conclusion of Corollary 5.2 for the labels of an admissible family of sets: independence over
`ℂ(z)`. No pivot is needed. Uses: OpenAI library. -/
theorem germs_independent [Algebra K ℂ] [∀ i, Nonempty (G i)] (hq : 2 ≤ q) (cq : Nat.Coprime q l)
    (t : Data l q I G) (ht : tests C t) (adm : Admissible C t Λ) (j : K →+* L)
    (nodes : ∀ b, ∀ x ∈ N b, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    AlgebraicIndependent II185.base (fun z : Label N G Λ => germAt F z) := by
  have H := II261.germs (C := C) t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos N F j hq cq
    (tests_auxiliary t ht hq cq adm) nodes eqF
  have H' := H.comp (toIndex (by omega)) (toIndex_injective (by omega))
  have expand_congr (n n' : ℕ) (h : n = n') (h0 : n ≠ 0) (h0' : n' ≠ 0) (f : PowerSeries K) :
      PowerSeries.expand n h0 f = PowerSeries.expand n' h0' f := by
    subst h
    rfl
  have e : (fun z : Label N G Λ => germAt F z) =
      II261.germ Pair.index Pair.part Pair.pos N F ∘ toIndex (q := q) (by omega) := by
    funext z
    have h1 := (split_label (q := q) (by omega) z.property.1).2.2.1
    exact congrArg (fun f => II185.inc (PowerSeries.map (algebraMap K ℂ) f))
      (expand_congr _ _ h1.symm _ _ _)
  rw [e]
  exact H'

end Lists

section Printed
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type} [∀ i, Nonempty (G i)]

/-- **Proposition 5.3 (i)**, values and germs. One index `c`, and a set `Λ` of labels for which `u(n)/u(n') ∈ Q^ℤ`
implies `u(n) = u(n')`, where `u(n) = part q n` is the part of `n` at the primes of `q`. The pivot condition (1.3) is
required over all positive `n`.

Uses: OpenAI library (through Theorem A.1).
Difference: the pivot is required at all selected nodes; choose `N i` empty for `i ≠ c`. -/
theorem labels_one_index (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (c : I) (Λ : Set ℕ)
    (separated : ∀ n ∈ Λ, ∀ n' ∈ Λ, ∀ r : ℤ,
      (part q n : ℚ) = part q n' * (Q q : ℚ) ^ r → part q n = part q n') :
    (∀ α : K, 0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      (∀ b : Block N, ∀ h : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n →
        (weight t b.1 b.2.val d).eval (α ^ (q ^ h * n)) ≠ 0) →
      AlgebraicIndependent K (fun z : Label N G (fun i => {n | i = c ∧ n ∈ Λ}) => valueAt α F z.val)) ∧
    AlgebraicIndependent II185.base (fun z : Label N G (fun i => {n | i = c ∧ n ∈ Λ}) => germAt F z) := by
  have adm : Admissible (AlgebraicClosure (ZMod ℓ)) t (fun i => {n | i = c ∧ n ∈ Λ}) := by
    refine Or.inl ⟨c, fun i hi => ?_, fun n hn n' hn' => separated n hn.2 n' hn'.2⟩
    ext n
    simp [hi]
  refine ⟨fun α lo hi piv => ?_, germs_independent hq hqℓ t residual adm j permitted F eqF⟩
  refine values_independent hq hqℓ t residual adm j permitted F eqF α lo hi (fun _ => True) ?_
    (fun _ _ _ _ _ _ _ => trivial)
  intro b h
  obtain ⟨d, hd, hn⟩ := piv b h
  exact ⟨d, hd, fun n h0 _ => hn n h0⟩

/-- **Proposition 5.3 (i), the particular case**: one can take all `n` with `Q ∤ n`. -/
theorem separated_of_not_dvd (hq : 2 ≤ q) : ∀ n ∈ {n : ℕ | 0 < n ∧ ¬ Q q ∣ n},
    ∀ n' ∈ {n : ℕ | 0 < n ∧ ¬ Q q ∣ n}, ∀ r : ℤ,
      (part q n : ℚ) = part q n' * (Q q : ℚ) ^ r → part q n = part q n' :=
  fun _ hn _ hn' => eq_of_quotient hq (fun h => hn.2 (h.trans (part_dvd (by omega) hn.1)))
    (fun h => hn'.2 (h.trans (part_dvd (by omega) hn'.1)))

/-- **Proposition 5.3 (ii)**, values and germs. Several indices; each `Ā_c` has a periodic root in `C^×` and either has a free
root at `1` or has only periodic nonzero roots (`II252.good`). The labels are all `n > 0` with `q ∤ n`, and the
pivot condition is required over them.

Uses: OpenAI library (through Theorem A.1). -/
theorem labels_several_indices (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (roots : ∀ i, II252.good q (red (AlgebraicClosure (ZMod ℓ)) (t.A i)))
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    (∀ α : K, 0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      (∀ b : Block N, ∀ h : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → ¬ q ∣ n →
        (weight t b.1 b.2.val d).eval (α ^ (q ^ h * n)) ≠ 0) →
      AlgebraicIndependent K (fun z : Label N G (fun _ => {n | ¬ q ∣ n}) => valueAt α F z.val)) ∧
    AlgebraicIndependent II185.base (fun z : Label N G (fun _ => {n | ¬ q ∣ n}) => germAt F z) := by
  have adm : Admissible (AlgebraicClosure (ZMod ℓ)) t (fun _ => {n | ¬ q ∣ n}) :=
    Or.inr ⟨roots, fun _ _ hn => hn⟩
  refine ⟨fun α lo hi piv => ?_, germs_independent hq hqℓ t residual adm j permitted F eqF⟩
  refine values_independent hq hqℓ t residual adm j permitted F eqF α lo hi (fun n => ¬ q ∣ n) piv ?_
  intro _ n hn h0 m _ hm hd
  exact hn ((hm.symm.dvd_of_dvd_mul_left hd).trans (part_dvd (by omega) h0))

set_option maxHeartbeats 1000000 in
/-- **Proposition 5.3, last assertion**: the rank and ideal formulas at all positive powers, in (ii), and in (i) when
`g_* = 1`. The list consists of the values `u_k` of derivatives of solutions at `α^(n_k)`, with arbitrary `n_k > 0`.
Each label is written `n_k = q^(e_k) m_k a_k`, with `q ∤ m_k a_k`, `(m_k, q) = 1` and `a_k = u(m_k a_k)`; `w k` is the
coordinate with label `m_k a_k` in the data with the inputs `F(x^a)`. It has the index, node, input and orders `j, r, s`
of `z k`, which is the second conclusion, an equality of coordinates. For every `H ≥ e_k` that satisfies the pivot
condition at the nodes of the list (`pivot_dilate` writes it for the given weights), the affine forms of the `u_k` in
the values at depth `H` have a matrix `A` and a vector `b` for which `trdeg_K K(u) = rank A`, and the ideal of
relations is generated by `∑ λ_k (X_k - b_k)`, `Aᵀ λ = 0`.

Uses: OpenAI library (through Theorem A.1). -/
theorem rank_at_all_positive_powers (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (lo : 0 < ‖algebraMap K ℂ α‖) (hi : ‖algebraMap K ℂ α‖ < 1)
    (m : ℕ) (z : Fin m → Coord G N) (positive : ∀ k, 0 < (z k).2.2.1)
    (indices : (g q = 1 ∧ ∃ c, ∀ k, (z k).1.1 = c) ∨
      ∀ i, II252.good q (red (AlgebraicClosure (ZMod ℓ)) (t.A i))) :
    ∃ (Λ : I → Set ℕ) (e : Fin m → ℕ) (w : Fin m → Idx q G N (Pair.index (q := q) (Λ := Λ))),
      (∀ i, ∀ n ∈ Λ i, ¬ q ∣ n) ∧
      (∀ k, (⟨⟨(w k).val.1.1.index, (w k).val.1.2⟩, (w k).val.2.1,
        q ^ e k * ((w k).val.2.2.1 * (w k).val.1.1.part), (w k).val.2.2.2⟩ : Coord G N) = z k) ∧
      (let T := dilate t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos
       let M := fun b : Pair q Λ => N b.index
       let V := rawAt (q := q) Pair.index Pair.part N F α
       let u := fun k => valueAt α F (z k)
       let s := factor (q := q) Pair.index Pair.part N
       let ok := fun H => ∀ k, e k ≤ H ∧ pivot T M α H (w k).val.1
       (∃ H, ok H) ∧ ∀ H, ok H →
        ∃ (d : ℕ) (f : Fin d ↪ Idx q G N (Pair.index (q := q) (Λ := Λ))) (b : Fin m → K)
            (A : Matrix (Fin m) (Fin d) K),
          (∀ k, let R := advance (row T M α) (e k) (w k) (H - e k)
                b k = (s (w k))⁻¹ * R.1 ∧
                (∀ i, A k i = (s (w k))⁻¹ * R.2 (f i) * s (f i)) ∧ ↑R.2.support ⊆ Set.range f) ∧
          AffineFormula A b u (V H ∘ f) ∧ RankFormula A b u) := by
  classical
  have hq0 : 0 < q := by omega
  -- the sets of labels
  obtain ⟨Λ, nd, adm, hΛ⟩ : ∃ Λ : I → Set ℕ, (∀ i, ∀ n ∈ Λ i, ¬ q ∣ n) ∧
      Admissible (AlgebraicClosure (ZMod ℓ)) t Λ ∧ ∀ k, ∀ n, 0 < n → ¬ q ∣ n → n ∈ Λ (z k).1.1 := by
    rcases indices with ⟨hg, c, hc⟩ | roots
    · refine ⟨fun i => {n | i = c ∧ 0 < n ∧ ¬ q ∣ n}, fun i n hn => hn.2.2, Or.inl ⟨c, fun i hi => ?_, ?_⟩,
        fun k n h0 hn => ⟨hc k, h0, hn⟩⟩
      · ext n
        simp [hi]
      · intro n hn n' hn'
        have h1 := separated_of_not_dvd hq
        rw [root_eq hq hg] at h1
        rw [root_eq hq hg]
        exact h1 n hn.2 n' hn'.2
    · exact ⟨fun _ => {n | ¬ q ∣ n}, fun _ _ hn => hn, Or.inr ⟨roots, fun _ _ hn => hn⟩,
        fun k n _ hn => hn⟩
  choose e n' hn' en using fun k =>
    Nat.exists_eq_pow_mul_and_not_dvd (positive k).ne' q (by omega)
  have pos' (k) : 0 < n' k := Nat.pos_of_ne_zero fun h => (positive k).ne' (by rw [en k, h, mul_zero])
  let z' : Fin m → Label N G Λ := fun k =>
    ⟨⟨(z k).1, (z k).2.1, n' k, (z k).2.2.2⟩, pos' k, hΛ k _ (pos' k) (hn' k)⟩
  let w := fun k => toIndex hq0 (z' k)
  have prod (k) : (w k).val.2.2.1 * (w k).val.1.1.part = n' k := (split_label hq0 (pos' k)).2.2.1
  have same (k) : (⟨⟨(w k).val.1.1.index, (w k).val.1.2⟩, (w k).val.2.1,
      q ^ e k * ((w k).val.2.2.1 * (w k).val.1.1.part), (w k).val.2.2.2⟩ : Coord G N) = z k := by
    rw [prod k, ← en k]
    rfl
  refine ⟨Λ, e, w, nd, same, ?_⟩
  have H := II263.rank (C := AlgebraicClosure (ZMod ℓ)) t (Pair.index (q := q) (Λ := Λ)) Pair.part Pair.pos N F
    j α hq hqℓ (tests_auxiliary t residual hq hqℓ adm) permitted eqF lo hi m w e
  have hu : (fun k => valueAt α F (z k)) =
      fun k => rawAt (q := q) Pair.index Pair.part N F α (e k) (w k) := by
    funext k
    change valueAt α F (z k) = value α (F (z k).1 (z k).2.1)
      (q ^ e k * (w k).val.2.2.1 * (w k).val.1.1.part) (z k).2.2.2.1 (z k).2.2.2.2.1 (z k).2.2.2.2.2
    rw [mul_assoc, prod k, ← en k]
    rfl
  rw [hu]
  exact H

end Printed

section Test
/-- For `q = 4` one has `g_* = 2`, `Q = 2`: the labels `1` and `2` are not separated, as in Example 5.4. -/
theorem base_four : II249.g 4 = 2 ∧ II249.Q 4 = 2 := by
  have h1 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two]
  have h2 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  have h3 : II249.g 4 = 2 := by
    simp [II249.g, h1, h2]
  exact ⟨h3, by rw [II249.Q, h1, Finset.prod_singleton, h2, h3]; norm_num⟩

/-- For `q = 12` one has `g_* = 1`, so (i) gives the rank assertion at all positive powers. -/
theorem base_twelve : II249.g 12 = 1 := by
  have h1 : (3 : ℕ) ∈ (12 : ℕ).primeFactors := by simp [Nat.prime_three]
  have h2 : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 3 * 2 ^ 2 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide)]
  exact Nat.dvd_one.mp (h2 ▸ Finset.gcd_dvd h1)

end Test
end CandidateII.Joint.Labels
