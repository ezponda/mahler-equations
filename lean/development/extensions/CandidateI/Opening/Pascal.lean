import CandidateI.PrincipalNotation
import CandidateI.Places
import CandidateI.SparsePlaceControl
import ArticleOne.I4BaseJointSeedBox

/-!
# The opening example of Article I: the series, its equation and the rank calculation

`G(z) = ∑_{a,c ≥ 0} binom(a+c, a) z^{2^a 3^c}` and `G(z) - G(z²) - G(z³) = z` (Section 1, formula (1)).

* `opening_pas`: formula (1), for power series and for the sums on the open unit disc.
* `numerators_rank`: the numerators `1, X, Y` modulo `1 - X - Y`: rank two, and any two are a basis.
* `numerators_class`: `N(V_2, V_3) G` is rational exactly when `1 - X - Y` divides `N`.
* `classes_rank`: the classes of `G(z), G(z²), G(z³)`: rank two, and any two are a basis.

The values are in `CandidateI.Opening.PascalPlaces` and, for the complex embedding, in `Principal.abstract_statement`.
No external input.
-/

set_option autoImplicit false

open ArticleI MvPolynomial I4Contacto

noncomputable section
namespace CandidateI.Opening

/-! ## The coefficients of `G` -/

theorem coeff_V (d n : ℕ) (f : Series) :
    PowerSeries.coeff n (V d f) = if d ∣ n then PowerSeries.coeff (n / d) f else 0 := by
  rw [V, PowerSeries.coeff_mk]

theorem pascal_rec {G : Series} (hG : Pascal G) (n : ℕ) :
    PowerSeries.coeff n G = (if n = 1 then 1 else 0) +
      (if 2 ∣ n then PowerSeries.coeff (n / 2) G else 0) +
      (if 3 ∣ n then PowerSeries.coeff (n / 3) G else 0) := by
  have h := congrArg (PowerSeries.coeff n) hG.2
  rw [map_sub, map_sub, coeff_V, coeff_V, PowerSeries.coeff_X] at h
  linear_combination h

theorem not_two_dvd (c : ℕ) : ¬ 2 ∣ 3 ^ c := fun h => by
  have := Nat.prime_two.dvd_of_dvd_pow h
  omega

theorem not_three_dvd (a : ℕ) : ¬ 3 ∣ 2 ^ a := fun h => by
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

theorem two_dvd (a c : ℕ) : 2 ^ (a + 1) * 3 ^ c = 2 * (2 ^ a * 3 ^ c) := by ring

theorem three_dvd (a c : ℕ) : 2 ^ a * 3 ^ (c + 1) = 3 * (2 ^ a * 3 ^ c) := by ring

/-- `[z^{2^a 3^c}] G = binom(a+c, a)`. -/
theorem pascal_binomial {G : Series} (hG : Pascal G) (N : ℕ) : ∀ a c : ℕ, a + c = N →
    PowerSeries.coeff (2 ^ a * 3 ^ c) G = ((a + c).choose a : K) := by
  induction N with
  | zero =>
    intro a c h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
    rw [pascal_rec hG]
    norm_num
  | succ N ih =>
    intro a c h
    rw [pascal_rec hG]
    rcases a with _ | a
    · obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have h2 : ¬ 2 ∣ 2 ^ 0 * 3 ^ (c + 1) := by rw [pow_zero, one_mul]; exact not_two_dvd _
      have h1 : 2 ^ 0 * 3 ^ (c + 1) ≠ 1 := by rw [three_dvd]; omega
      rw [ite_eq_right h1, ite_eq_right h2, three_dvd, ite_eq_left (Dvd.intro _ rfl),
        Nat.mul_div_cancel_left _ (by norm_num), ih 0 c (by omega)]
      simp
    rcases c with _ | c
    · have h3 : ¬ 3 ∣ 2 ^ (a + 1) * 3 ^ 0 := by rw [pow_zero, mul_one]; exact not_three_dvd _
      have h1 : 2 ^ (a + 1) * 3 ^ 0 ≠ 1 := by rw [two_dvd]; omega
      rw [ite_eq_right h1, ite_eq_right h3, two_dvd, ite_eq_left (Dvd.intro _ rfl),
        Nat.mul_div_cancel_left _ (by norm_num), ih a 0 (by omega)]
      simp
    · have h1 : 2 ^ (a + 1) * 3 ^ (c + 1) ≠ 1 := by rw [two_dvd]; omega
      have e2 : 2 ^ (a + 1) * 3 ^ (c + 1) / 2 = 2 ^ a * 3 ^ (c + 1) := by
        rw [two_dvd, Nat.mul_div_cancel_left _ (by norm_num)]
      have e3 : 2 ^ (a + 1) * 3 ^ (c + 1) / 3 = 2 ^ (a + 1) * 3 ^ c := by
        rw [three_dvd, Nat.mul_div_cancel_left _ (by norm_num)]
      have d2 : 2 ∣ 2 ^ (a + 1) * 3 ^ (c + 1) := ⟨_, two_dvd _ _⟩
      have d3 : 3 ∣ 2 ^ (a + 1) * 3 ^ (c + 1) := ⟨_, three_dvd _ _⟩
      rw [ite_eq_right h1, ite_eq_left d2, ite_eq_left d3, e2, e3, ih a (c + 1) (by omega),
        ih (a + 1) c (by omega), show a + 1 + (c + 1) = (a + (c + 1)) + 1 by omega,
        show a + 1 + c = a + (c + 1) by omega, Nat.choose_succ_succ, Nat.cast_add, zero_add]

theorem pascal_other {G : Series} (hG : Pascal G) (n : ℕ) :
    (∀ a c : ℕ, n ≠ 2 ^ a * 3 ^ c) → PowerSeries.coeff n G = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hG.1
    have h1 : n ≠ 1 := by simpa using h 0 0
    have e2 : (if 2 ∣ n then PowerSeries.coeff (n / 2) G else 0) = 0 := by
      split_ifs with d
      · obtain ⟨m, rfl⟩ := d
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        exact ih m (by omega) fun a c e => h (a + 1) c (by rw [e]; ring)
      · rfl
    have e3 : (if 3 ∣ n then PowerSeries.coeff (n / 3) G else 0) = 0 := by
      split_ifs with d
      · obtain ⟨m, rfl⟩ := d
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        exact ih m (by omega) fun a c e => h a (c + 1) (by rw [e]; ring)
      · rfl
    rw [pascal_rec hG, ite_eq_right h1, e2, e3, add_zero, add_zero]

theorem exponents_injective : Function.Injective fun u : ℕ × ℕ => 2 ^ u.1 * 3 ^ u.2 := by
  have f2 (a c : ℕ) : (2 ^ a * 3 ^ c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  have f3 (a c : ℕ) : (2 ^ a * 3 ^ c).factorization 3 = c := by
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  have h' : 2 ^ a * 3 ^ c = 2 ^ b * 3 ^ d := h
  have x := f2 a c
  have y := f3 a c
  rw [h', f2] at x
  rw [h', f3] at y
  rw [x, y]

/-- `G(z) = ∑_{a,c} binom(a+c, a) z^{2^a 3^c}` on the disc, with absolute convergence. -/
theorem pascal_sum {G : Series} (hG : Pascal G) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun u : ℕ × ℕ => ‖((u.1 + u.2).choose u.1 : ℂ) * z ^ (2 ^ u.1 * 3 ^ u.2)‖) ∧
    HasSum (fun u : ℕ × ℕ => ((u.1 + u.2).choose u.1 : ℂ) * z ^ (2 ^ u.1 * 3 ^ u.2))
      (∑' n, term G z n) := by
  have sol : SolutionOn pair G := by simpa [Vone] using pascalSolution hG one_pos
  have conv := converges sol z hz
  have terms : (fun u : ℕ × ℕ => ((u.1 + u.2).choose u.1 : ℂ) * z ^ (2 ^ u.1 * 3 ^ u.2)) =
      term G z ∘ fun u : ℕ × ℕ => 2 ^ u.1 * 3 ^ u.2 := by
    funext u
    rw [Function.comp_apply, term, pascal_binomial hG _ u.1 u.2 rfl, map_natCast]
  have zero (n : ℕ) (hn : n ∉ Set.range fun u : ℕ × ℕ => 2 ^ u.1 * 3 ^ u.2) : term G z n = 0 := by
    rw [term, pascal_other hG n fun a c e => hn ⟨(a, c), e.symm⟩, map_zero, zero_mul]
  constructor
  · have h := conv.comp_injective exponents_injective
    refine h.congr fun u => ?_
    exact congrArg norm (congrFun terms u).symm
  · rw [terms, exponents_injective.hasSum_iff zero]
    exact conv.of_norm.hasSum

/-- **Article I, Section 1, formula (1)** (label `pas`). `G(z) = ∑_{a,c ≥ 0} binom(a+c, a) z^{2^a 3^c}`
satisfies `G(z) - G(z²) - G(z³) = z`: first as a power series (the equation and `G(0) = 0` determine it, and its
coefficients are the binomial ones), then as an absolutely convergent double series on the open unit disc.
Uses: none. Difference: none. -/
theorem opening_pas :
    (∃! G : Series, PowerSeries.constantCoeff G = 0 ∧ G - V 2 G - V 3 G = PowerSeries.X) ∧
    (∀ G : Series, PowerSeries.constantCoeff G = 0 → G - V 2 G - V 3 G = PowerSeries.X →
      (∀ a c : ℕ, PowerSeries.coeff (2 ^ a * 3 ^ c) G = ((a + c).choose a : K)) ∧
      ∀ n : ℕ, (∀ a c : ℕ, n ≠ 2 ^ a * 3 ^ c) → PowerSeries.coeff n G = 0) ∧
    let g : ℂ → ℂ := fun z => ∑' u : ℕ × ℕ, ((u.1 + u.2).choose u.1 : ℂ) * z ^ (2 ^ u.1 * 3 ^ u.2)
    ∀ z : ℂ, ‖z‖ < 1 →
      Summable (fun u : ℕ × ℕ => ‖((u.1 + u.2).choose u.1 : ℂ) * z ^ (2 ^ u.1 * 3 ^ u.2)‖) ∧
      g z - g (z ^ 2) - g (z ^ 3) = z := by
  refine ⟨⟨ArticleI.G, pascalG, fun f h => pascalUnique h⟩, fun G zero eq =>
    ⟨fun a c => pascal_binomial ⟨zero, eq⟩ _ a c rfl, pascal_other ⟨zero, eq⟩⟩, ?_⟩
  intro g z hz
  have hG := pascalG
  have pw (k : ℕ) (hk : k ≠ 0) : ‖z ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hk
  have val {w : ℂ} (hw : ‖w‖ < 1) : HasSum (term ArticleI.G w) (g w) := by
    have h := pascal_sum hG hw
    have e : g w = ∑' n, term ArticleI.G w n := h.2.tsum_eq
    rw [e]
    have sol : SolutionOn pair ArticleI.G := by simpa [Vone] using pascalSolution hG one_pos
    exact (converges sol w hw).of_norm.hasSum
  refine ⟨(pascal_sum hG hz).1, ?_⟩
  have r := PascalAbstract.values_relation hG (val hz) (val (pw 2 two_ne_zero))
    (val (pw 3 three_ne_zero))
  linear_combination r

/-! ## The rank calculation -/

section Triple
variable {M : Type*} [AddCommGroup M] [Module K M] {u v w : M}

/-- If `u`, `v` are independent and `w = u - v`, the span of the three has dimension two and any two of them are
a basis of it. -/
theorem triple_rank (ind : LinearIndependent K ![u, v]) (rel : w = u - v) :
    Module.finrank K (Submodule.span K {u, v, w}) = 2 ∧
    (LinearIndependent K ![u, v] ∧ Submodule.span K {u, v} = Submodule.span K {u, v, w}) ∧
    (LinearIndependent K ![u, w] ∧ Submodule.span K {u, w} = Submodule.span K {u, v, w}) ∧
    (LinearIndependent K ![v, w] ∧ Submodule.span K {v, w} = Submodule.span K {u, v, w}) := by
  have key : ∀ s t : K, s • u + t • v = 0 → s = 0 ∧ t = 0 := LinearIndependent.pair_iff.mp ind
  have cover (x y : M) (hx : x ∈ ({u, v, w} : Set M)) (hy : y ∈ ({u, v, w} : Set M))
      (a : u ∈ Submodule.span K {x, y}) (b : v ∈ Submodule.span K {x, y})
      (c : w ∈ Submodule.span K {x, y}) :
      Submodule.span K {x, y} = Submodule.span K {u, v, w} := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro z (rfl | rfl)
      exacts [hx, hy]
    · rintro z (rfl | rfl | rfl)
      exacts [a, b, c]
  have first (x y : M) : x ∈ Submodule.span K {x, y} := Submodule.subset_span (by simp)
  have second (x y : M) : y ∈ Submodule.span K {x, y} := Submodule.subset_span (by simp)
  have uv : Submodule.span K {u, v} = Submodule.span K {u, v, w} :=
    cover u v (by simp) (by simp) (first _ _) (second _ _)
      (Submodule.mem_span_pair.mpr ⟨1, -1, by rw [rel]; module⟩)
  refine ⟨?_, ⟨ind, uv⟩, ⟨LinearIndependent.pair_iff.mpr fun s t h => ?_, ?_⟩,
    ⟨LinearIndependent.pair_iff.mpr fun s t h => ?_, ?_⟩⟩
  · rw [← uv, show ({u, v} : Set M) = Set.range ![u, v] by simp [Matrix.range_cons, Matrix.range_empty,
      Set.union_comm, Set.pair_comm]]
    simpa using finrank_span_eq_card ind
  · rw [rel] at h
    have := key (s + t) (-t) (by rw [← h]; module)
    exact ⟨by linear_combination this.1 + this.2, by linear_combination -this.2⟩
  · exact cover u w (by simp) (by simp) (first _ _)
      (Submodule.mem_span_pair.mpr ⟨1, -1, by rw [rel]; module⟩) (second _ _)
  · rw [rel] at h
    have := key t (s - t) (by rw [← h]; module)
    exact ⟨by linear_combination this.2 + this.1, this.1⟩
  · exact cover v w (by simp) (by simp) (Submodule.mem_span_pair.mpr ⟨1, 1, by rw [rel]; module⟩)
      (first _ _) (second _ _)

end Triple

/-- **Article I, Section 1, "Functional rank"**: the numerators `1, X, Y` modulo `1 - X - Y`. In the vector space
`K[X,Y]/(1 - X - Y)` the class of `Y` is the class of `1 - X`, the span of the three classes has dimension two, and any two of
them form a basis of it. Uses: none. Difference: none. -/
theorem numerators_rank :
    let q := ((Ideal.span {(1 - X 0 - X 1 : MvPolynomial (Fin 2) K)}).restrictScalars K).mkQ
    q (X 1) = q (1 - X 0) ∧
    Module.finrank K (Submodule.span K {q 1, q (X 0), q (X 1)}) = 2 ∧
    (LinearIndependent K ![q 1, q (X 0)] ∧
      Submodule.span K {q 1, q (X 0)} = Submodule.span K {q 1, q (X 0), q (X 1)}) ∧
    (LinearIndependent K ![q 1, q (X 1)] ∧
      Submodule.span K {q 1, q (X 1)} = Submodule.span K {q 1, q (X 0), q (X 1)}) ∧
    (LinearIndependent K ![q (X 0), q (X 1)] ∧
      Submodule.span K {q (X 0), q (X 1)} = Submodule.span K {q 1, q (X 0), q (X 1)}) := by
  intro q
  have rel : q (X 1) = q (1 - X 0) := by
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [Submodule.restrictScalars_mem,
      show (X 1 - (1 - X 0) : MvPolynomial (Fin 2) K) = -(1 - X 0 - X 1) by ring]
    exact neg_mem (Ideal.subset_span rfl)
  have rel' : q (X 1) = q 1 - q (X 0) := rel.trans (map_sub q 1 (X 0))
  refine ⟨rel, triple_rank (LinearIndependent.pair_iff.mpr fun s t h => ?_) rel'⟩
  rw [← map_smul, ← map_smul, ← map_add] at h
  have h := (Submodule.restrictScalars_mem K _ _).mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp h
  have h0 := congrArg (eval ![(0 : K), 1]) hp
  have h1 := congrArg (eval ![(1 : K), 0]) hp
  have s0 : 0 = s := by simpa [MvPolynomial.smul_eval] using h0
  have t0 : 0 = s + t := by simpa [MvPolynomial.smul_eval] using h1
  exact ⟨s0.symm, by linear_combination s0 - t0⟩

/-- **Article I, Section 1, "Functional rank"**: the reduction to numerators. For every polynomial `N` in the two
substitutions, `N(V_2, V_3) G` is a rational function exactly when `1 - X - Y` divides `N`. So the class of
`N(V_2, V_3) G` is determined by `N` modulo `1 - X - Y`, and conversely. Uses: none. Difference: none. -/
theorem numerators_class {G : Series} (hG : Pascal G) (N : MvPolynomial pair K) :
    cl (applyOp pair N G) = 0 ↔ pascalOperator ∣ N := by
  let L : Labels := {none}
  let A : Unit → L → MvPolynomial pair K := fun _ _ => N
  have eq : ∀ _ : Unit, applyOp pair pascalOperator (applyOp pair N G) = expression pair L (A ()) := by
    intro _
    rw [← opMul primePair _ _ hG.1, mul_comm, opMul primePair _ _ hG.1, pascalAction, hG.2, expression,
      Finset.univ_unique, Finset.sum_singleton]
    exact congrArg _ I4Base.SeedBox.impulseSeed_eq_X.symm
  have h := (ArticleI.functionalRank primePair pascalOperatorNe (A := A)
    (f := fun _ : Unit => applyOp pair N G) (fun _ => opNormalized _ hG.1) eq).1 fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at h
  have c : cl (applyOp pair N G) = 0 ↔ applyOp pair N G ∈ rational := Submodule.Quotient.mk_eq_zero rational
  rw [c, h]
  exact ⟨fun h => h ⟨none, Finset.mem_singleton_self _⟩, fun h _ => h⟩

theorem classes_pair {G : Series} (hG : Pascal G) :
    LinearIndependent K ![cl G, cl (V 2 G)] ∧ cl (V 3 G) = cl G - cl (V 2 G) := by
  constructor
  · convert rowIndependent hG 2 using 1
    funext i
    fin_cases i <;> simp [Vone]
  · have := cellRelation hG 0 0
    simp only [cell, zero_add, pow_zero, pow_one, mul_one, one_mul, Vone] at this
    rw [this]
    abel

/-- **Article I, Section 1, "Functional rank"**: the classes of `G(z), G(z²), G(z³)` modulo rational functions. Their
span has dimension two, and any two of them form a basis of it. Uses: none.
Difference: classes are taken in `K[[z]]` modulo rational functions, as in `Principal.theorem_A`. -/
theorem classes_rank {G : Series} (hG : Pascal G) :
    cl (V 3 G) = cl G - cl (V 2 G) ∧
    Module.finrank K (Submodule.span K {cl G, cl (V 2 G), cl (V 3 G)}) = 2 ∧
    (LinearIndependent K ![cl G, cl (V 2 G)] ∧
      Submodule.span K {cl G, cl (V 2 G)} = Submodule.span K {cl G, cl (V 2 G), cl (V 3 G)}) ∧
    (LinearIndependent K ![cl G, cl (V 3 G)] ∧
      Submodule.span K {cl G, cl (V 3 G)} = Submodule.span K {cl G, cl (V 2 G), cl (V 3 G)}) ∧
    (LinearIndependent K ![cl (V 2 G), cl (V 3 G)] ∧
      Submodule.span K {cl (V 2 G), cl (V 3 G)} = Submodule.span K {cl G, cl (V 2 G), cl (V 3 G)}) :=
  ⟨(classes_pair hG).2, triple_rank (classes_pair hG).1 (classes_pair hG).2⟩

end CandidateI.Opening
end
