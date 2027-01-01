import StableI.Face.Dominance
import ArticleOne.I4ContactoAnglePrimitiveProfile

/-!
# Nonsingular ray matrices without the subspace theorem

This file applies the valuation-dominance criterion of
`StableI.Face.Dominance` to the ray matrices of the historical project
(`I4Contacto.Angles.rayRow` with the quotients `rayQuotient`).

* `direction_injective_of_pos`: at a fixed prime, two distinct primitive bases
  never have the same positive weight. This is the coordinatewise distinctness
  used in the printed proof (subsection `rayscale` of Article I); it follows
  from unique factorization and primitivity, not from injectivity of whole
  profiles.
* `coordinateGap`: a uniform gap `Δ > 0` within every coordinate, comparisons
  with zero included.
* `topHeavySchedule`: scale exponents `E` whose consecutive gaps dominate the
  spread of all higher levels. This is the ordering of the printed schedule
  `H_j = H_0 M^(F_{n_*} - F_j)`, written from the bottom scale `X`.
* `rayDet_ne_zero`: every square ray matrix built at distinct levels of such a
  schedule is nonsingular for all large `M`.

The historical proof of the same nonsingularity (`I4Contacto.Angles.nonsingular`)
takes the rational `p`-adic subspace theorem as a hypothesis. Nothing here uses
it.
-/

namespace StableI.Face

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset Filter
open scoped Classical

variable {S : Alphabet}

/-- Valuation of a base at a prime of the alphabet. -/
theorem index_factorization (hs : PrimeSet S) (a : Expn S) (p : S) :
    (index S a).factorization p = a p := indexFactor hs a p

/-- An exponent vector is determined by its base. -/
theorem index_injective (hs : PrimeSet S) : Function.Injective (index S) := by
  intro a b e
  ext p
  rw [← index_factorization hs a p, ← index_factorization hs b p, e]

/-- **Coordinatewise distinctness.** At a fixed prime `p`, two primitive bases
with the same positive weight are equal. -/
theorem direction_injective_of_pos (hs : PrimeSet S) {a b : Expn S}
    (pa : 1 < index S a) (pb : 1 < index S b) (pra : PrimitiveRay a) (prb : PrimitiveRay b)
    (p : S) (pos : 0 < a p)
    (eq : Effective.direction a p = Effective.direction b p) : a = b := by
  have lA : 0 < log (index S a : ℝ) := log_pos (by exact_mod_cast pa)
  have lB : 0 < log (index S b : ℝ) := log_pos (by exact_mod_cast pb)
  have lp : 0 < log (p.val : ℝ) := log_pos (by exact_mod_cast (hs _ p.property).one_lt)
  have cross : (a p : ℝ) * log (index S b : ℝ) = (b p : ℝ) * log (index S a : ℝ) := by
    have h : (a p : ℝ) * log p.val / log (index S a) = (b p : ℝ) * log p.val / log (index S b) := eq
    rw [div_eq_div_iff lA.ne' lB.ne'] at h
    apply mul_right_cancel₀ lp.ne'
    linear_combination h
  -- The two bases are powers of each other.
  have pw : (index S b) ^ (a p) = (index S a) ^ (b p) := by
    have pos₁ : (0 : ℝ) < ((index S b) ^ (a p) : ℕ) := by exact_mod_cast pow_pos (by omega) _
    have pos₂ : (0 : ℝ) < ((index S a) ^ (b p) : ℕ) := by exact_mod_cast pow_pos (by omega) _
    have l : log (((index S b) ^ (a p) : ℕ) : ℝ) = log (((index S a) ^ (b p) : ℕ) : ℝ) := by
      push_cast
      rw [log_pow, log_pow, cross]
    exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr pos₁) (Set.mem_Ioi.mpr pos₂) l
  have vec : (a p) • b = (b p) • a := by
    apply index_injective hs
    rw [indexNsmul, indexNsmul, pw]
  have coord (q : S) : a p * b q = b p * a q := by
    simpa using congrArg (fun v : Expn S => v q) vec
  -- Primitivity forces equal multipliers.
  have g : univ.gcd (fun q : S => a p * b q) = univ.gcd (fun q : S => b p * a q) := by
    congr 1; funext q; exact coord q
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, prb, pra] at g
  have same : a p = b p := by simpa using g
  ext q
  have c := coord q
  rw [same] at c
  have bp : 0 < b p := same ▸ pos
  exact (Nat.eq_of_mul_eq_mul_left bp c).symm

theorem direction_pos_iff (hs : PrimeSet S) {a : Expn S} (pa : 1 < index S a) (p : S) :
    0 < Effective.direction a p ↔ 0 < a p := by
  have lA : 0 < log (index S a : ℝ) := log_pos (by exact_mod_cast pa)
  have lp : 0 < log (p.val : ℝ) := log_pos (by exact_mod_cast (hs _ p.property).one_lt)
  unfold Effective.direction
  constructor
  · intro h
    by_contra z
    rw [Nat.eq_zero_of_not_pos z, Nat.cast_zero, zero_mul, zero_div] at h
    exact lt_irrefl _ h
  · intro h
    have : (0 : ℝ) < a p := by exact_mod_cast h
    positivity

/-- **Uniform coordinate gap.** For distinct primitive bases there is `Δ > 0`
such that, at every prime, a positive weight differs from every other weight
of the list, including the zero weight of the constant column, by at least
`Δ`. -/
theorem coordinateGap {ι : Type} [Fintype ι] (hs : PrimeSet S) (base : ι → Expn S)
    (distinct : Function.Injective base) (pos : ∀ i, 1 < index S (base i))
    (primitive : ∀ i, PrimitiveRay (base i)) :
    ∃ Δ > 0, ∀ i j : Option ι, i ≠ j → ∀ p : S, 0 < rayProfile base i p →
      Δ ≤ |rayProfile base i p - rayProfile base j p| := by
  have sep (i j : Option ι) (ne : i ≠ j) (p : S) (h : 0 < rayProfile base i p) :
      0 < |rayProfile base i p - rayProfile base j p| := by
    apply abs_pos.mpr
    intro z
    cases i with
    | none => exact lt_irrefl _ h
    | some i =>
      cases j with
      | none =>
        simp only [rayProfile, Pi.zero_apply] at z h
        linarith
      | some j =>
        apply ne
        have e : Effective.direction (base i) p = Effective.direction (base j) p := by
          simp only [rayProfile] at z
          linarith
        have ap : 0 < base i p := (direction_pos_iff hs (pos i) p).mp h
        exact congrArg some (distinct (direction_injective_of_pos hs (pos i) (pos j)
          (primitive i) (primitive j) p ap e))
  let v (t : Option ι × Option ι × S) : ℝ :=
    if h : t.1 ≠ t.2.1 ∧ 0 < rayProfile base t.1 t.2.2 then
      |rayProfile base t.1 t.2.2 - rayProfile base t.2.1 t.2.2| else 1
  have vpos (t) : 0 < v t := by
    unfold v
    split
    · next h => exact sep _ _ h.1 _ h.2
    · norm_num
  let V := insert (1 : ℝ) (univ.image v)
  have hV : V.Nonempty := insert_nonempty _ _
  refine ⟨V.min' hV, ?_, ?_⟩
  · obtain h | h := mem_insert.mp (min'_mem V hV)
    · rw [h]; norm_num
    · obtain ⟨t, -, e⟩ := mem_image.mp h
      rw [← e]; exact vpos t
  intro i j ne p h
  have l := min'_le V (v (i, j, p)) (mem_insert_of_mem (mem_image_of_mem v (mem_univ _)))
  have hv : v (i, j, p) = |rayProfile base i p - rayProfile base j p| := by
    simp only [v, ne, h, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
  exact l.trans_eq hv

/-- Rounding of the quotient exponent, measured by the logarithm of the base. -/
theorem quotientLog (a : Expn S) (base : 1 < index S a) {X M : ℝ} (px : 1 ≤ X) (pM : 1 ≤ M)
    (e : ℕ) :
    |((⌊log (X * M ^ e) / log (index S a)⌋₊ - ⌊log X / log (index S a)⌋₊ : ℕ) : ℝ) *
        log (index S a) - e * log M| ≤ log (index S a) := by
  set L := log (index S a : ℝ)
  have pl : 0 < L := log_pos (by exact_mod_cast base)
  have pm : 0 < M := by linarith
  have px' : 0 < X := by linarith
  set u := log X / L
  set y := log (X * M ^ e) / L
  have pu : 0 ≤ u := div_nonneg (log_nonneg px) pl.le
  have uy : u ≤ y := div_le_div_of_nonneg_right
    (log_le_log px' (le_mul_of_one_le_right px'.le (one_le_pow₀ pM))) pl.le
  have d : ⌊u⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono uy
  have gap : (y - u) * L = e * log M := by
    simp only [u, y]
    rw [log_mul px'.ne' (pow_ne_zero _ pm.ne'), log_pow]
    field_simp
    ring
  have le : |((⌊y⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) - (y - u)| ≤ 1 := by
    rw [Nat.cast_sub d, abs_le]
    constructor <;> linarith [Nat.floor_le pu, Nat.floor_le (pu.trans uy),
      Nat.lt_floor_add_one u, Nat.lt_floor_add_one y]
  rw [← gap, ← sub_mul, abs_mul, abs_of_pos pl]
  nlinarith

/-- Distances from the top level of the schedule `topHeavySchedule`. -/
noncomputable def topHeavyDistance (n : ℕ) (Δ c : ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => topHeavyDistance n Δ c t + ⌈(n * (topHeavyDistance n Δ c t : ℝ) + c) / Δ⌉₊

/-- **Top-heavy schedule.** Exponents `E` with `E 0 = 0` whose consecutive gaps
up to `N` dominate `n` times the spread of all higher levels, plus `c`. -/
theorem topHeavySchedule (N n : ℕ) {Δ c : ℝ} (pΔ : 0 < Δ) :
    ∃ E : ℕ → ℕ, E 0 = 0 ∧ Monotone E ∧
      ∀ r < N, n * ((E N : ℝ) - E (r + 1)) + c ≤ Δ * ((E (r + 1) : ℝ) - E r) := by
  let D := topHeavyDistance n Δ c
  have Dsucc (t : ℕ) : D (t + 1) = D t + ⌈(n * (D t : ℝ) + c) / Δ⌉₊ := rfl
  have Dmono : Monotone D := monotone_nat_of_le_succ fun t => by rw [Dsucc]; omega
  refine ⟨fun r => D N - D (N - r), by simp, ?_, ?_⟩
  · intro r r' h
    show D N - D (N - r) ≤ D N - D (N - r')
    have := Dmono (Nat.sub_le_sub_left h N)
    have := Dmono (Nat.sub_le N r')
    omega
  intro r hr
  have e₁ : N - r = (N - (r + 1)) + 1 := by omega
  have l₁ : D (N - (r + 1)) ≤ D N := Dmono (Nat.sub_le _ _)
  have l₂ : D (N - r) ≤ D N := Dmono (Nat.sub_le _ _)
  simp only
  rw [Nat.sub_self, Nat.cast_sub (Dmono (Nat.zero_le _)), Nat.cast_sub l₁, Nat.cast_sub l₂, e₁,
    Dsucc]
  have hD : (D 0 : ℝ) = 0 := by simp [D, topHeavyDistance]
  push_cast
  have ceil := Nat.le_ceil ((n * (D (N - (r + 1)) : ℝ) + c) / Δ)
  rw [hD]
  have := (div_le_iff₀ pΔ).mp ceil
  nlinarith

/-- **Nonsingular ray matrices.** Let the bases of `I` be distinct primitive
rays with a uniform coordinate gap `Δ`, and let `E` be a top-heavy schedule up
to the level `N` for the size `n ≥ |I|` and the coefficient exponent `A`.
For all large `M`, every square matrix whose rows are ray rows
(`rayRow`, all coefficients nonzero and at most `C ≤ M^A`) at distinct levels
of `J ⊆ [0, N]` is nonsingular. -/
theorem rayDet_ne_zero {ι : Type} (hs : PrimeSet S) (I : Finset ι) (base : ι → Expn S)
    (basePos : ∀ i ∈ I, 1 < index S (base i))
    {L Δ A : ℝ} (pL : 0 ≤ L) (pΔ : 0 < Δ)
    (bL : ∀ i ∈ I, log (index S (base i)) ≤ L)
    (gap : ∀ i j : Option ↥I, i ≠ j → ∀ p : S,
      0 < rayProfile (fun i : ↥I => base i.val) i p →
      Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p - rayProfile (fun i : ↥I => base i.val) j p|)
    {n N : ℕ} (hn : I.card ≤ n) (E : ℕ → ℕ) (Emono : Monotone E)
    (sched : ∀ r < N, n * ((E N : ℝ) - E (r + 1)) + ((n + 1) * A + 1) ≤
      Δ * ((E (r + 1) : ℝ) - E r)) :
    ∀ᶠ M : ℝ in atTop, ∀ (J : Finset ℕ) {X : ℝ} {C : ℕ}, J ⊆ range (N + 1) → 1 ≤ X →
      0 < C → (C : ℝ) ≤ M ^ A →
      ∀ (e : Option ↥I ↪ ↥J) (T : Matrix (Option ↥I) (Option ↥I) ℤ),
        (∀ u, rayRow I (rayQuotient base X M E) C (e u).val (T u)) → T.det ≠ 0 := by
  let K₀ := (4 + 2 * n) * L + log n.factorial + ∑ ℓ ∈ S, log (ℓ : ℝ)
  have pK₀ : 0 ≤ K₀ := by
    have : 0 ≤ log (n.factorial : ℝ) := log_natCast_nonneg _
    have : 0 ≤ ∑ ℓ ∈ S, log (ℓ : ℝ) := sum_nonneg fun _ _ => log_natCast_nonneg _
    positivity
  filter_upwards [eventually_ge_atTop (exp K₀)] with M hM
  intro J X C hJ pX pC cap e T rows
  have M1 : 1 ≤ M := (one_le_exp pK₀).trans hM
  have Mpos : 0 < M := by linarith
  have logM : K₀ ≤ log M := by
    have := log_le_log (exp_pos _) hM
    rwa [log_exp] at this
  have lM : 0 ≤ log M := log_nonneg M1
  have logC : log (C : ℝ) ≤ A * log M := by
    have := log_le_log (by exact_mod_cast pC) cap
    rwa [log_rpow Mpos] at this
  -- Coefficients of the rows.
  choose c hc h₀ h₁ using rows
  -- Transport to `Fin`.
  let s := Fintype.card (Option ↥I)
  let φ : Fin s ≃ Option ↥I := (Fintype.equivFin (Option ↥I)).symm
  have hs' : s ≤ n + 1 := by
    simp only [s, Fintype.card_option, Fintype.card_coe]; omega
  let b (i : ↥I) : ℕ := index S (base i.val)
  let q (x : Fin s) (i : ↥I) : ℕ :=
    ⌊log (X * M ^ E (e (φ x)).val) / log (b i)⌋₊ - ⌊log X / log (b i)⌋₊
  let β (y : Fin s) : ℕ := Option.elim (φ y) 1 b
  let w (y : Fin s) (ℓ : ℕ) : ℝ :=
    if h : ℓ ∈ S then rayProfile (fun i : ↥I => base i.val) (φ y) ⟨ℓ, h⟩ else 0
  let ρ (x : Fin s) : ℕ := (e (φ x)).val
  let k (x y : Fin s) : ℕ := Option.elim (φ y) 0 (q x)
  let c' (x y : Fin s) : ℤ := c (φ x) (φ y)
  have quot (x : Fin s) (i : ↥I) :
      rayQuotient base X M E (e (φ x)).val i.val = b i ^ q x i := by
    simp only [rayQuotient, powerQuotient, b, q]
    exact indexNsmul _ _
  have entries (x y : Fin s) : (T.submatrix φ φ) x y = c' x y * (β y : ℤ) ^ k x y := by
    simp only [Matrix.submatrix_apply, c', β, k]
    cases hy : φ y with
    | none => simp [h₀]
    | some i =>
      simp only [Option.elim, h₁, quot]
      push_cast
      rfl
  have bpos (i : ↥I) : 1 < b i := basePos i.val i.property
  have hβ (y : Fin s) : 0 < β y := by
    simp only [β]
    cases φ y with
    | none => exact one_pos
    | some i => exact lt_trans one_pos (bpos i)
  have hw (y : Fin s) (ℓ : ℕ) : 0 ≤ w y ℓ := by
    simp only [w]
    split
    · cases φ y with
      | none => simp [rayProfile]
      | some i => exact (Effective.bounded hs _).1 _
    · exact le_rfl
  have hnt (x y : Fin s) (ne : x ≠ y) : 1 < β x ∨ 1 < β y := by
    have ne' : φ x ≠ φ y := fun h => ne (φ.injective h)
    simp only [β]
    cases hx : φ x with
    | some i => left; exact bpos i
    | none =>
      cases hy : φ y with
      | some j => right; exact bpos j
      | none => exact absurd (hx.trans hy.symm) ne'
  have hpos (y : Fin s) (h : 1 < β y) : ∃ ℓ ∈ S, 0 < w y ℓ := by
    simp only [β] at h
    cases hy : φ y with
    | none => rw [hy] at h; simp [Option.elim] at h
    | some i =>
      have one : ∃ p : S, 0 < base i.val p := by
        by_contra! z
        have : index S (base i.val) = 1 := by
          unfold index
          exact prod_eq_one fun p _ => by rw [Nat.eq_zero_of_le_zero (z p), pow_zero]
        have := bpos i
        simp only [b] at this
        omega
      obtain ⟨p, hp⟩ := one
      refine ⟨p.val, p.property, ?_⟩
      simp only [w, p.property, ↓reduceDIte, hy, rayProfile, Subtype.coe_eta]
      exact (direction_pos_iff hs (bpos i) p).mpr hp
  have hgap (x y : Fin s) (ne : x ≠ y) (ℓ : ℕ) (hℓ : ℓ ∈ S) (h : 0 < w x ℓ) :
      Δ ≤ |w x ℓ - w y ℓ| := by
    simp only [w, hℓ, ↓reduceDIte] at h ⊢
    exact gap _ _ (fun e => ne (φ.injective e)) _ h
  have hρ : Function.Injective ρ := fun x y h =>
    φ.injective (e.injective (Subtype.val_injective h))
  have hρN (x : Fin s) : ρ x ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (hJ (e (φ x)).property))
  have hc' (x y : Fin s) : c' x y ≠ 0 ∧ ((c' x y).natAbs : ℝ) ≤ C :=
    ⟨(hc _ _).1, by exact_mod_cast (hc _ _).2⟩
  have happ (x y : Fin s) (ℓ : ℕ) (hℓ : ℓ ∈ S) :
      |(k x y : ℝ) * ((β y).factorization ℓ : ℝ) * log ℓ - E (ρ x) * log M * w y ℓ| ≤ L := by
    simp only [k, β, w, hℓ, ↓reduceDIte]
    cases hy : φ y with
    | none => simp [Option.elim, rayProfile, pL]
    | some i =>
      simp only [Option.elim, rayProfile]
      have f : (b i).factorization ℓ = base i.val ⟨ℓ, hℓ⟩ :=
        index_factorization hs (base i.val) ⟨ℓ, hℓ⟩
      have a := quotientApprox hs (base i.val) (bpos i) pX M1 (E (ρ x)) ⟨ℓ, hℓ⟩
      have pq : ((powerQuotient (base i.val) X M (E (ρ x))) ⟨ℓ, hℓ⟩ : ℝ) =
          (q x i : ℝ) * base i.val ⟨ℓ, hℓ⟩ := by
        simp [powerQuotient, q, b, ρ]
      rw [f]
      rw [pq] at a
      refine le_trans (le_of_eq ?_) (a.trans (bL _ i.property))
      congr 1
  have hsize (x y : Fin s) (h : 1 < β y) :
      |(k x y : ℝ) * log (β y) - E (ρ x) * log M| ≤ L := by
    simp only [k, β] at h ⊢
    cases hy : φ y with
    | none => rw [hy] at h; simp [Option.elim] at h
    | some i =>
      simp only [Option.elim]
      exact (quotientLog (base i.val) (bpos i) pX M1 (E (ρ x))).trans (bL _ i.property)
  -- The schedule in logarithmic units.
  let Tlog (r : ℕ) : ℝ := E r * log M
  have Tmono : Monotone Tlog := fun r r' h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Emono h) lM
  let K := (4 + 2 * n) * L + (n + 1) * log (C : ℝ) + log n.factorial + ∑ ℓ ∈ S, log (ℓ : ℝ)
  have hK (ℓ : ℕ) (hℓ : ℓ ∈ S) :
      (4 + 2 * n) * L + (n + 1) * log (C : ℝ) + log n.factorial + log ℓ ≤ K := by
    have := single_le_sum (f := fun ℓ : ℕ => log (ℓ : ℝ)) (fun _ _ => log_natCast_nonneg _) hℓ
    simp only [K]
    linarith
  have hier (r : ℕ) (hr : r < N) :
      n * (Tlog N - Tlog (r + 1)) + K ≤ Δ * (Tlog (r + 1) - Tlog r) := by
    have h := mul_le_mul_of_nonneg_right (sched r hr) lM
    have hC : (n + 1 : ℝ) * log C ≤ (n + 1) * A * log M := by
      have := mul_le_mul_of_nonneg_left logC (by positivity : (0 : ℝ) ≤ n + 1)
      linarith
    simp only [Tlog, K]
    simp only [K₀] at logM
    nlinarith
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast pC
  have det := det_ne_zero_of_dominance S hs n N Tlog Tmono pΔ.le pL C1 hK hier s hs'
    (T.submatrix φ φ) β w ρ k c' hβ hw hnt hpos hgap hρ hρN hc' entries
    (fun x y ℓ hℓ => by simpa only [Tlog] using happ x y ℓ hℓ)
    (fun x y h => by simpa only [Tlog] using hsize x y h)
  rwa [Matrix.det_submatrix_equiv_self] at det

end StableI.Face
