import Core.Exclude141

/-!
# The equations of the longer test for the second parameter

Article II, Corollary 5.13 (`ext:longer-test`). `ChainEquations ℓ σ A B D h u` is the system
(`ext:chain-test`) for the unknowns `u 0, …, u h`:
`σ u_0 - u_0 = D/A`, and `σ u_j - A^(ℓ^j - 1) u_j = (B^(ℓ^(j-1)) u_{j-1} - B (σ u_{j-1})^ℓ) / A` for `1 ≤ j ≤ h`.

* `chainEquations_one`: for `h = 1` the system is the pair of (R2)(a) and (K2).
* `exclude_long`: the step of Lemma 3.9 at an active last position `l > 0`, for the longer system. Two
  additive polynomials `P ≠ 0`, `Q` that satisfy the equations following (`norm:intertwine`) give a solution
  `u : ℕ → Ω` of the system for every `h`: the coefficients of `Σ = P⁻¹ Q` in the lower expansion.
  The proof computes with sequences of coefficients and the twisted product `skewMul`, in which `τ c = c^ℓ τ`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long

open Finset Polynomial II131 II140

section Equations
variable {F : Type} [Field F]

/-- The system (`ext:chain-test`) for `u 0, …, u h`; the other values of `u` do not occur. The second line
is written for `j + 1` in the place of `j`. -/
def ChainEquations (ℓ : ℕ) (σ : F → F) (A B D : F) (h : ℕ) (u : ℕ → F) : Prop :=
  σ (u 0) - u 0 = D / A ∧
  ∀ j < h, σ (u (j + 1)) - A ^ (ℓ ^ (j + 1) - 1) * u (j + 1) =
    (B ^ ℓ ^ j * u j - B * σ (u j) ^ ℓ) / A

variable {ℓ : ℕ} {σ : F → F} {A B D : F}

theorem ChainEquations.mono {h k : ℕ} {u : ℕ → F} (hk : h ≤ k)
    (H : ChainEquations ℓ σ A B D k u) : ChainEquations ℓ σ A B D h u :=
  ⟨H.1, fun j hj => H.2 j (hj.trans_le hk)⟩

/-- For `h = 1` the system is the pair of equations in (R2)(a). -/
theorem chainEquations_one : (∃ u : ℕ → F, ChainEquations ℓ σ A B D 1 u) ↔
    ∃ u v : F, σ u - u = D / A ∧ σ v - A ^ (ℓ - 1) * v = B / A * (u - σ u ^ ℓ) := by
  constructor
  · rintro ⟨u, h0, h1⟩
    refine ⟨u 0, u 1, h0, ?_⟩
    have h2 := h1 0 one_pos
    simp only [zero_add, pow_one, pow_zero] at h2
    rw [h2]
    ring
  · rintro ⟨u, v, h0, h1⟩
    refine ⟨fun n => if n = 0 then u else v, by simpa using h0, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [zero_add, pow_one, pow_zero, one_ne_zero, ite_false, ite_true]
    rw [h1]
    ring

/-- If `D = 0` the system has the solution zero for every `h`, so the test forces `D ≠ 0`. -/
theorem chainEquations_zero (hℓ : ℓ ≠ 0) (hσ : σ 0 = 0) (h : ℕ) :
    ChainEquations ℓ σ A B 0 h (fun _ => 0) :=
  ⟨by simp [hσ], fun j _ => by simp [hσ, hℓ]⟩

end Equations

section Twist
variable {K : Type} [Field K] {p : ℕ}

/-- The coefficients of `(∑ f_i τ^i) (∑ g_j τ^j)`, where `τ c = c^p τ`. -/
def skewMul (p : ℕ) (f g : ℕ → K) (k : ℕ) : K := ∑ z ∈ antidiagonal k, f z.1 * g z.2 ^ p ^ z.1

/-- The coefficients of `a + b τ`. -/
def lin (a b : K) (k : ℕ) : K := if k = 0 then a else if k = 1 then b else 0

variable [hp : Fact p.Prime] [CharP K p]

theorem twist_add (f g h : ℕ → K) : skewMul p f (g + h) = skewMul p f g + skewMul p f h := by
  funext k
  simp only [skewMul, Pi.add_apply, add_pow_char_pow, mul_add, sum_add_distrib]

theorem twist_assoc (f g h : ℕ → K) : skewMul p (skewMul p f g) h = skewMul p f (skewMul p g h) := by
  funext k
  have L : skewMul p (skewMul p f g) h k = ∑ z ∈ antidiagonal k, ∑ y ∈ antidiagonal z.1,
      f y.1 * g y.2 ^ p ^ y.1 * h z.2 ^ p ^ (y.1 + y.2) := by
    refine sum_congr rfl fun z _ => ?_
    rw [skewMul, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_antidiagonal.mp hy]
  have R : skewMul p f (skewMul p g h) k = ∑ z ∈ antidiagonal k, ∑ y ∈ antidiagonal z.2,
      f z.1 * g y.1 ^ p ^ z.1 * h y.2 ^ p ^ (z.1 + y.1) := by
    refine sum_congr rfl fun z _ => ?_
    rw [skewMul, sum_pow_char_pow, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add, add_comm y.1, mul_assoc]
  rw [L, R, sum_sigma', sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc, mul_assoc])

omit hp [CharP K p] in
theorem twist_lin_zero (f : ℕ → K) (a b : K) : skewMul p f (lin a b) 0 = f 0 * a := by
  simp [skewMul, lin]

omit [CharP K p] in
theorem twist_lin_succ (f : ℕ → K) (a b : K) (n : ℕ) :
    skewMul p f (lin a b) (n + 1) = f (n + 1) * a ^ p ^ (n + 1) + f n * b ^ p ^ n := by
  rw [skewMul, Finset.Nat.sum_antidiagonal_succ']
  congr 1
  rw [sum_eq_single_of_mem (n, 0) (by simp)]
  · simp [lin]
  · rintro ⟨i, j⟩ hz hne
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hz)
    simp [lin, hj, hp.out.ne_zero]

omit hp [CharP K p] in
theorem lin_twist_zero (g : ℕ → K) (a b : K) : skewMul p (lin a b) g 0 = a * g 0 := by
  simp [skewMul, lin]

omit hp [CharP K p] in
theorem lin_twist_succ (g : ℕ → K) (a b : K) (n : ℕ) :
    skewMul p (lin a b) g (n + 1) = a * g (n + 1) + b * g n ^ p := by
  rw [skewMul, Finset.Nat.sum_antidiagonal_succ]
  congr 1
  · simp [lin]
  rw [sum_eq_single_of_mem (0, n) (by simp)]
  · simp [lin]
  · rintro ⟨i, j⟩ hz hne
    have hi : i ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hz)
    simp [lin, hi]

omit hp [CharP K p] in
/-- If the first `n` coefficients of `f` vanish, the coefficient `n + j` of a product contains
`g j` in one term and `g i`, `i < j`, in the others. -/
theorem twist_low (f g : ℕ → K) {n : ℕ} (low : ∀ k < n, f k = 0) :
    (∀ k < n, skewMul p f g k = 0) ∧ ∀ j, skewMul p f g (n + j) =
      f n * g j ^ p ^ n + ∑ i : Fin j, f (n + j - i.val) * g i.val ^ p ^ (n + j - i.val) := by
  constructor
  · intro k hk
    refine sum_eq_zero fun z hz => ?_
    have := mem_antidiagonal.mp hz
    rw [low z.1 (by omega), zero_mul]
  · intro j
    rw [skewMul, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← sum_subset (s₁ := range (j + 1)) (range_subset_range.mpr (by omega))]
    · rw [sum_range_succ, Nat.add_sub_cancel, add_comm, sum_range]
    · intro i hi' hi
      rw [mem_range] at hi hi'
      rw [low (n + j - i) (by omega), zero_mul]

omit [Field K] hp [CharP K p] in
theorem exists_recursion (G : (j : ℕ) → (Fin j → K) → K) :
    ∃ u : ℕ → K, ∀ j, u j = G j (fun i => u i.val) := by
  let u : ℕ → K := WellFounded.fix (C := fun _ => K) (wellFounded_lt (α := ℕ))
    (fun j ih => G j (fun i => ih i.val i.isLt))
  exact ⟨u, fun j => WellFounded.fix_eq (C := fun _ => K) (wellFounded_lt (α := ℕ))
    (fun j ih => G j (fun i => ih i.val i.isLt)) j⟩

omit [CharP K p] in
/-- Division on the left: `f u = g` has a solution if `f` begins at the index `n` and `g` not before. -/
theorem exists_quotient [IsAlgClosed K] (f g : ℕ → K) {n : ℕ} (low : ∀ k < n, f k = 0)
    (nz : f n ≠ 0) (low' : ∀ k < n, g k = 0) : ∃ u : ℕ → K, skewMul p f u = g := by
  choose rt hrt using fun x : K => IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos n)
  obtain ⟨u, hu⟩ := exists_recursion (fun j (v : Fin j → K) =>
    rt ((g (n + j) - ∑ i : Fin j, f (n + j - i.val) * v i ^ p ^ (n + j - i.val)) / f n))
  refine ⟨u, funext fun k => ?_⟩
  by_cases hk : k < n
  · rw [(twist_low f u low).1 k hk, low' k hk]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
    rw [(twist_low f u low).2 j]
    have h1 : u j ^ p ^ n =
        (g (n + j) - ∑ i : Fin j, f (n + j - i.val) * u i.val ^ p ^ (n + j - i.val)) / f n := by
      conv_lhs => rw [hu j]
      exact hrt _
    rw [h1, mul_div_cancel₀ _ nz]
    ring

/-- Cancellation on the left. -/
theorem twist_left_cancel (f g h : ℕ → K) {n : ℕ} (low : ∀ k < n, f k = 0) (nz : f n ≠ 0)
    (e : skewMul p f g = skewMul p f h) : g = h := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have E := congrFun e (n + j)
    rw [(twist_low f g low).2 j, (twist_low f h low).2 j,
      sum_congr rfl (fun (i : Fin j) _ => by rw [ih i.val i.isLt])] at E
    have E1 : g j ^ p ^ n = h j ^ p ^ n := mul_left_cancel₀ nz (add_right_cancel E)
    exact iterateFrobenius_inj K p n (by simpa only [iterateFrobenius_def] using E1)

end Twist

section Exclusion
variable {K : Type} [Field K] [Infinite K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The equation `P ∘ (aX + bX^p) + F ∘ dX = (lX + mX^p) ∘ σP` between additive polynomials, read in
the coefficients of the powers `X^(p^k)`. -/
theorem coefficients (P F : K[X]) (σ : K ≃+* K) (a b d l m : K) (h : AdditiveEval P)
    (e : P.comp (block p a b) + F.comp (C d * X) = (block p l m).comp (P.map σ.toRingHom)) :
    skewMul p (fun k => P.coeff (p ^ k)) (lin a b) + (fun k => F.coeff (p ^ k) * d ^ p ^ k) =
      skewMul p (lin l m) (fun k => σ (P.coeff (p ^ k))) := by
  funext k
  rcases k with _ | n
  · have E := II140.read P F σ a b d l m h e 1
    have h1 : ¬ p ∣ 1 := hp.out.one_lt.ne' ∘ Nat.dvd_one.mp
    simp only [h1, ite_false, zero_pow hp.out.ne_zero, mul_zero, add_zero, pow_one] at E
    rw [Pi.add_apply, twist_lin_zero, lin_twist_zero]
    simpa only [pow_zero, pow_one] using E
  · have E := II140.nextCoeff P F σ a b d l m h e n
    rw [Pi.add_apply, twist_lin_succ, lin_twist_succ]
    linear_combination E

variable [IsAlgClosed K]

/-- **The exclusion at a positive last position** (proof of Corollary 5.13). `P` is the component at the last
active position and `Q` the preceding one. Under `σ f / f ≠ a^i / a^j` for `i ≠ j`, which (K1) gives, and if
the system (`ext:chain-test`) has no solution in `K` for all `h` at once, `P = 0`.

For `h = 1` in the place of all `h` this is the stable `II141.exclude`. -/
theorem exclude_long (P Q : K[X]) (σ : K ≃+* K) (a b d l m : K) (ha : a ≠ 0)
    (k1 : ∀ f : K, f ≠ 0 → ∀ i j : ℕ, σ f / f = a ^ i / a ^ j → i = j)
    (k2 : ¬ ∃ u : ℕ → K, ∀ h, ChainEquations p σ a b d h u)
    (ap : AdditiveEval P) (aq : AdditiveEval Q)
    (e : P.comp (block p a b) = (block p l m).comp (P.map σ.toRingHom))
    (f : Q.comp (block p a b) + P.comp (C d * X) = (block p l m).comp (Q.map σ.toRingHom)) :
    P = 0 := by
  classical
  by_contra pn
  -- the lowest term of `P`; `Q` has no lower one
  let z := P.support.min' (support_nonempty.mpr pn)
  have hz : z ∈ P.support := Finset.min'_mem _ _
  obtain ⟨n, hn⟩ := II129.powers p P ap hz
  have nz := mem_support_iff.mp hz
  have low (j : ℕ) (hj : j < z) : P.coeff j = 0 := by
    by_contra h
    exact (not_le_of_gt hj) (Finset.min'_le _ _ (mem_support_iff.mpr h))
  have pos : 0 < z := hn.symm ▸ pow_pos hp.out.pos n
  have E : P.comp (block p a b) + (0 : K[X]).comp (C d * X) =
      (block p l m).comp (P.map σ.toRingHom) := by simpa using e
  have A := II140.first P 0 σ a b d l m ap E z pos low
  simp only [coeff_zero, zero_mul, add_zero] at A
  have qlow (i : ℕ) (hi : i < z) : Q.coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra ne
      obtain ⟨j, hj⟩ := II129.powers p Q aq (mem_support_iff.mpr ne)
      have B := II140.first Q P σ a b d l m aq f i (hj.symm ▸ pow_pos hp.out.pos j)
        (fun k hk => ih k hk (hk.trans hi))
      rw [low i hi, zero_mul, add_zero] at B
      exact hi.ne (k1 _ (div_ne_zero ne nz) i z (II141.ratio σ ha ne nz B A))
  -- the coefficients of `P`, `Q` and of `u = P⁻¹ Q`
  let cp : ℕ → K := fun k => P.coeff (p ^ k)
  let cq : ℕ → K := fun k => Q.coeff (p ^ k)
  have lt (k : ℕ) (hk : k < n) : p ^ k < z := hn.symm ▸ Nat.pow_lt_pow_right hp.out.one_lt hk
  have lowp : ∀ k < n, cp k = 0 := fun k hk => low _ (lt k hk)
  have lowq : ∀ k < n, cq k = 0 := fun k hk => qlow _ (lt k hk)
  have nzp : cp n ≠ 0 := by
    change P.coeff (p ^ n) ≠ 0
    rwa [← hn]
  obtain ⟨u, hu⟩ := exists_quotient (p := p) cp cq lowp nzp lowq
  have eP : skewMul p cp (lin a b) = skewMul p (lin l m) (fun k => σ (cp k)) := by
    have h1 := coefficients P 0 σ a b d l m ap E
    simpa only [coeff_zero, zero_mul, show (fun _ : ℕ => (0 : K)) = 0 from rfl, add_zero] using h1
  have eQ : skewMul p cq (lin a b) + skewMul p cp (lin d 0) =
      skewMul p (lin l m) (fun k => σ (cq k)) := by
    rw [← coefficients Q P σ a b d l m aq f]
    congr 1
    funext k
    rcases k with _ | k
    · simp [twist_lin_zero, cp]
    · simp [twist_lin_succ, cp, hp.out.ne_zero]
  have eS : (fun k => σ (cq k)) = skewMul p (fun k => σ (cp k)) (fun k => σ (u k)) := by
    rw [← hu]
    funext k
    simp only [skewMul, map_sum, map_mul, map_pow]
  have key : skewMul p u (lin a b) + lin d 0 = skewMul p (lin a b) (fun k => σ (u k)) := by
    apply twist_left_cancel cp _ _ lowp nzp
    rw [twist_add, ← twist_assoc, ← twist_assoc, hu, eQ, eS, ← twist_assoc, eP]
  apply k2
  refine ⟨u, fun h => ⟨?_, fun j _ => ?_⟩⟩
  · have h0 := congrFun key 0
    rw [Pi.add_apply, twist_lin_zero, lin_twist_zero] at h0
    simp only [lin, ite_true] at h0
    rw [eq_div_iff ha]
    linear_combination -h0
  · have h1 := congrFun key (j + 1)
    rw [Pi.add_apply, twist_lin_succ, lin_twist_succ] at h1
    have h2 : lin d 0 (j + 1) = 0 := by
      simp [lin]
    rw [h2, add_zero] at h1
    have h3 : a ^ (p ^ (j + 1) - 1) * a = a ^ p ^ (j + 1) :=
      pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero) a
    rw [eq_div_iff ha]
    linear_combination -h1 - u (j + 1) * h3

end Exclusion
end CandidateII.Joint.Long
