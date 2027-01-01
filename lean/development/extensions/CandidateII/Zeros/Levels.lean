import CandidateII.Zeros.JetRanks

/-!
# Formula (6.1) for values from different levels (Article II, paragraph before the table of Section 6.2)

"The calculation applies to values from different levels if each is completed through the same order and the terminal jets
are independent." An observation is a pair `(l,n)`: the value `F(x^{q^l n})`, `l` a level, `n` a label prime to `q`. For a finite
set `S` of observations of level at most `h` and every `J ≥ 0` the numbers `(θ^j F)(x^{q^l n})`, `(l,n) ∈ S`, `0 ≤ j ≤ J`, have
transcendence degree `∑ i, max(0, J+1-e_i)`, where the `u^{e_i}` are the nonzero invariant factors of the transport of the values
to the depth `h`, at the point `x exp u`.

* `levelMatrix`: that transport matrix. The entry of the row `(l,n)` and the column `k` is `P_{k/n}((x exp u)^{q^l n})`, where `P_b`
  are the merged weights of `h - l` steps.
* `formula_6_1_levels`: the formula. `JetRanks.formula_6_1` is the case in which all levels are zero.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II229 Finset Filter
open II230 (off)
open scoped Classical Matrix

/-- An observation: a level and a label prime to `q`. -/
abbrev LevelLabel (q : ℕ) := ℕ × Lab q

/-- The exponent `q^l n` of the observation `(l,n)`. -/
def levelPower {q : ℕ} (p : LevelLabel q) : ℕ := q ^ p.1 * p.2.val

section Matrix
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)

/-- The terminal labels at the depth `h` reached from the observations in `S`. -/
def levelReached (h : ℕ) (S : Finset (LevelLabel q)) : Finset (Lab q) :=
  S.biUnion (fun p => reached a (h - p.1) {p.2})

theorem mem_levelReached {h : ℕ} {S : Finset (LevelLabel q)} {p : LevelLabel q} (hp : p ∈ S) {b : ℕ}
    (hb : b ∈ (merged a (h - p.1)).support) {k : Lab q} (hk : k.val = p.2.val * b) : k ∈ levelReached a h S :=
  mem_biUnion.mpr ⟨p, hp, mem_reached a (mem_singleton_self p.2) hb hk⟩

variable [CharZero K]

/-- The transport of the values `F(x^{q^l n})`, `(l,n) ∈ S`, to the depth `h`, at the point `x exp u`. -/
def levelMatrix (x : K) (h : ℕ) (S : Finset (LevelLabel q)) :
    Matrix S (levelReached a h S) (PowerSeries K) := fun p k =>
  if p.val.2.val ∣ k.val.val then
    Polynomial.aeval (expPoint x ^ levelPower p.val) (merged a (h - p.val.1) (k.val.val / p.val.2.val))
  else 0

/-- Factor of the row `((l,n),j)`: `j! / (q^l n)^j`. -/
def levelRow (S : Finset (LevelLabel q)) (N : ℕ) (p : S × Fin N) : K :=
  (p.2.val.factorial : K) / (levelPower p.1.val : K) ^ p.2.val

/-- The linear part of the transport of the jets `(θ^j F)(x^{q^l n})`, `(l,n) ∈ S`, `j < N`, to the depth `h`. -/
def levelJet (x : K) (h : ℕ) (S : Finset (LevelLabel q)) (N : ℕ) :
    Matrix (S × Fin N) (levelReached a h S × Fin N) K := fun p z =>
  jetRow a (x ^ q ^ p.1.val.1) (h - p.1.val.1) (p.1.val.2, p.2.val) (z.1.val, z.2.val)

theorem levelPower_pos (hq : 0 < q) (p : LevelLabel q) : 0 < levelPower p :=
  Nat.mul_pos (pow_pos hq _) p.2.property.1

theorem levelJet_eq (x : K) {h : ℕ} {S : Finset (LevelLabel q)} (hS : ∀ p ∈ S, p.1 ≤ h) (N : ℕ) :
    levelJet a x h S N = Matrix.diagonal (levelRow (K := K) S N) *
      (truncMatrix (levelMatrix a x h S) N * Matrix.diagonal (colFactor (K := K) h (levelReached a h S) N)) := by
  ext ⟨p, j⟩ ⟨k, i⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, levelJet, jetRow_apply, truncMatrix]
  simp only
  by_cases hij : i.val ≤ j.val
  swap
  · rw [ite_eq_right (fun hh => hij hh.2), ite_eq_right hij, zero_mul, mul_zero]
  rw [ite_eq_left hij, levelMatrix]
  by_cases hd : p.val.2.val ∣ k.val.val
  swap
  · rw [ite_eq_right (fun hh => hd hh.1), ite_eq_right hd, map_zero, zero_mul, mul_zero]
  rw [ite_eq_left ⟨hd, hij⟩, ite_eq_left hd, coeff_expand, II222.coeff, levelRow, colFactor]
  obtain ⟨d, hkd⟩ := hd
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (hS p.val p.property)
  simp only [levelPower]
  rw [hkd, Nat.mul_div_cancel_left d p.val.2.property.1, ht, Nat.add_sub_cancel_left, Nat.cast_add_choose, ← pow_mul]
  rw [show h - p.val.1 = s by omega, show q ^ h = q ^ p.val.1 * q ^ s by rw [← pow_add, ← hs]]
  have n0 : (p.val.2.val : K) ≠ 0 := Nat.cast_ne_zero.mpr p.val.2.property.1.ne'
  have q0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr a.pq.ne'
  have f1 : (i.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f2 : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

theorem rank_levelJet (x : K) {h : ℕ} {S : Finset (LevelLabel q)} (hS : ∀ p ∈ S, p.1 ≤ h) (N : ℕ) :
    (levelJet a x h S N).rank = (truncMatrix (levelMatrix a x h S) N).rank := by
  have u1 : IsUnit (Matrix.diagonal (levelRow (K := K) S N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (levelPower_pos a.pq p.1.val).ne')))).isUnit
  have u2 : IsUnit (Matrix.diagonal (colFactor (K := K) h (levelReached a h S) N)).det := by
    rw [Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr (fun p _ => colFactor_ne_zero a.pq h _ N p)).isUnit
  rw [levelJet_eq a x hS, Matrix.rank_mul_eq_right_of_isUnit_det _ _ u1,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ u2]

end Matrix

section Formula
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q m M : ℕ}

/-- `R_J`, with `N = J + 1`: the transcendence degree over `K` of `(θ^j F)(x^{q^l n})`, `(l,n) ∈ S`, `j < N`. -/
def levelDegree (f : PowerSeries K) (x : K) (S : Finset (LevelLabel q)) (N : ℕ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K
    (Set.range (fun p : S × Fin N => jets f (x ^ levelPower p.1.val) p.2.val)))

variable (e : Equation K q m M) {x : K}

/-- `R_J` is the rank of the linear part, at a depth `h` with independent terminal jets that is at least all the levels. -/
theorem levelDegree_eq_rank (hx : disk x) {h : ℕ}
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    {S : Finset (LevelLabel q)} (hS : ∀ p ∈ S, p.1 ≤ h) (N : ℕ) :
    levelDegree e.f x S N = ((levelJet e.a x h S N).rank : Cardinal) := by
  let g : levelReached e.a h S × Fin N → Obs q := fun z => (z.1.val, z.2.val)
  have hg : Function.Injective g := by
    intro z w hzw
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hzw)) (Fin.ext (congrArg Prod.snd hzw))
  refine (AffineElimination.affine_elimination (levelJet e.a x h S N)
    (fun p : S × Fin N => off e.a e.P ((x ^ q ^ p.1.val.1) ^ p.1.val.2.val) (h - p.1.val.1) p.2.val)
    (fun p : S × Fin N => jets e.f (x ^ levelPower p.1.val) p.2.val) (ai.comp g hg) ?_).1
  rintro ⟨⟨⟨l, n⟩, hp⟩, j⟩
  have hl : l ≤ h := hS _ hp
  have pt (k : ℕ) : (x ^ q ^ l) ^ (q ^ (h - l) * k) = x ^ (q ^ h * k) := by
    rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hl]
  have ai' : AlgebraicIndependent K (fun z : Obs q => jets e.f ((x ^ q ^ l) ^ (q ^ (h - l) * z.1.val)) z.2) := by
    simpa only [pt] using ai
  have key := jet_row e (disk_pow hx _ (pow_pos e.a.pq l)) (h - l) ai' (n, j.val)
  simp only [pt] at key
  have start : jets e.f (x ^ levelPower (l, n)) j.val = jets e.f ((x ^ q ^ l) ^ n.val) j.val := by
    rw [levelPower, ← pow_mul]
  refine (start.trans key).trans ?_
  rw [rowValue]
  congr 1
  have sub : (jetRow e.a (x ^ q ^ l) (h - l) (n, j.val)).support ⊆ univ.image g := by
    rintro ⟨k, i⟩ hz
    rw [Finsupp.mem_support_iff, jetRow_apply] at hz
    split at hz
    · next hc =>
      obtain ⟨⟨d, hd⟩, hi⟩ := hc
      simp only at hd hi hz
      have hs : d ∈ (merged e.a (h - l)).support := by
        rw [Finsupp.mem_support_iff]
        intro h0
        rw [hd, Nat.mul_div_cancel_left d n.property.1, h0] at hz
        apply hz
        have ez (r : ℕ) : euler^[r] (0 : Polynomial K) = 0 := by
          have := euler_iterate_monomial (K := K) r 0 0
          simpa using this
        simp [II222.coeff, ez]
      exact mem_image.mpr ⟨(⟨k, mem_levelReached e.a hp hs hd⟩, ⟨i, lt_of_le_of_lt hi j.isLt⟩), mem_univ _, rfl⟩
    · exact absurd rfl hz
  rw [Finsupp.sum_of_support_subset _ sub _ (fun _ _ => by rw [map_zero, zero_mul]),
    sum_image (fun a _ b _ hab => hg hab)]
  rfl

/-- **Formula (6.1) for values from different levels.** Let the terminal jets at the depth `h` be independent, let the levels
of the observations in `S` be at most `h`, and let `u^{e_1}, …, u^{e_r}` be the nonzero invariant factors of `levelMatrix`. If each value
is completed through the order `J`, then `R_J = ∑ i, max(0, J+1-e_i)` and `R_J - R_{J-1} = #{i : e_i ≤ J}`. -/
theorem formula_6_1_levels (hx : disk x) {h : ℕ}
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    {S : Finset (LevelLabel q)} (hS : ∀ p ∈ S, p.1 ≤ h) {r : ℕ} {ε : Fin r → ℕ}
    (smith : SmithBases (levelMatrix e.a x h S) r ε) (J : ℕ) :
    levelDegree e.f x S (J + 1) = ((∑ i, (J + 1 - ε i) : ℕ) : Cardinal) ∧
    levelDegree e.f x S (J + 1) = levelDegree e.f x S J + ((univ.filter (fun i => ε i ≤ J)).card : Cardinal) := by
  have key (N : ℕ) : levelDegree e.f x S N = ((∑ i, (N - ε i) : ℕ) : Cardinal) := by
    rw [levelDegree_eq_rank e hx ai hS, rank_levelJet e.a x hS, rank_truncMatrix smith]
  refine ⟨key _, ?_⟩
  rw [key, key, sum_succ_sub]
  push_cast
  rfl

/-- Under deep independence for all orders, for every finite set of observations at a point there are a depth and exponents as
in the formula. -/
theorem exists_formula_6_1_levels (deep : DeepJets e) (hx : disk x) (S : Finset (LevelLabel q)) :
    ∃ (h r : ℕ) (ε : Fin r → ℕ), (∀ p ∈ S, p.1 ≤ h) ∧ Nonempty (SmithBases (levelMatrix e.a x h S) r ε) ∧
      ∀ J : ℕ, levelDegree e.f x S (J + 1) = ((∑ i, (J + 1 - ε i) : ℕ) : Cardinal) := by
  obtain ⟨h, hh, ai⟩ := ((eventually_ge_atTop (S.sup Prod.fst)).and (deep x hx)).exists
  have hS (p : LevelLabel q) (hp : p ∈ S) : p.1 ≤ h := (le_sup (f := Prod.fst) hp).trans hh
  obtain ⟨r, ε, ⟨smith⟩⟩ := exists_smithBases (levelMatrix e.a x h S)
  exact ⟨h, r, ε, hS, ⟨smith⟩, fun J => (formula_6_1_levels e hx ai hS smith J).1⟩

end Formula

end CandidateII.Zeros
