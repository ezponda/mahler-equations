import BandGradeIsolation
import BandRaySpan

/-! The binomial case after factorization of the fixed denominator. -/
namespace ArticleI.Manuscript
open Finset Filter MvPolynomial
open scoped Classical Topology

/-- At sufficiently large scales the grouped identity lies in the ray
subspace if the denominator is a product of distinct ray factors.
The factors can contain arbitrary powers in their own direction. -/
theorem binomialBandEventuallyRay {I J : Type} [Fintype I] [Fintype J]
    (S : Alphabet) [Nonempty (↥S)] (u : I → S →₀ ℕ) (d : I → Polynomial K)
    (nonzero : ∀ i, u i ≠ 0) (unit : ∀ i, (d i).coeff 0 = 1)
    (w : S → ℝ) (mass : ∀ i, 0 < ∑ q : S, w q * u i q)
    (rayDistinct : Function.Injective (fun i p => (u i p : ℝ)/(∑ q : S, w q*u i q)))
    (D : MvPolynomial S K) (norm : constantCoeff D = 1)
    (product : D = ∏ i, (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K))
    (coprime : Pairwise fun i j => IsRelPrime
      (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K)
      (Polynomial.aeval (rayMonomial S (u j)) (d j) : MvPolynomial S K))
    (T : ℕ → ℝ) (v : J → S → ℝ) (distinct : Function.Injective v)
    (vone : ∀ j, (∑ p : S, w p*v j p) = 1)
    (A U : ℕ → MvPolynomial S K) (B : ℕ → RowRing S) (E : ℕ → J → MvPolynomial S K)
    (numerator : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b ∈ (A n).support,
      dist (fun p : S => (b p : ℝ)/T n) 0 < ε)
    (groups : ∀ j, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ∈ (E n j).support,
      dist (fun p : S => (a p : ℝ)/T n) (v j) < ε)
    (equation : ∀ n, (D : RowRing S)*B n = (A n : RowRing S))
    (identity : ∀ n, A n = D*U n+∑ j, E n j) :
    ∀ᶠ n in atTop, B n ∈ rayOperators S := by
  let ray (i : I) (p : S) := (u i p : ℝ)/(∑ q : S, w q*u i q)
  let exception (j : J) : Option I :=
    if h : ∃ i, ray i = v j then some (Classical.choose h) else none
  have off (i : I) (j : J) (no : some i ≠ exception j) : v j ≠ ray i := by
    intro eq
    have e : ∃ k, ray k = v j := ⟨i,eq.symm⟩
    apply no
    simp only [exception,dif_pos e,Option.some.injEq]
    exact rayDistinct (eq.symm.trans (Classical.choose_spec e).symm)
  have pairs : ∀ᶠ n in atTop, ∀ i j k, j ≠ k → ∀ a ∈ (E n j).support,
      ∀ b ∈ (E n k).support, rayBandGrade (u i) a ≠ rayBandGrade (u i) b := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases ne : j = k
    · exact Eventually.of_forall (fun _ h => (h ne).elim)
    · have ex : ∃ p, v j p ≠ v k p := by
        by_contra no
        push Not at no
        exact ne (distinct (funext no))
      obtain ⟨p,hp⟩ := ex
      have impossible : (v j p-v k p)*(∑ q : S, w q*u i q) ≠
          (u i p : ℝ)*((∑ q : S, w q*v j q)-∑ q : S, w q*v k q) := by
        rw [vone,vone,sub_self,mul_zero]
        exact mul_ne_zero (sub_ne_zero.mpr hp) (mass i).ne'
      exact (rayGradeSetsEventuallyDistinct (u i) (fun n => (E n j).support)
        (fun n => (E n k).support) T (v j) (v k) w (groups j) (groups k)
        ⟨p,impossible⟩).mono (fun _ h _ => h)
  have numer : ∀ᶠ n in atTop, ∀ i j, some i ≠ exception j →
      ∀ a ∈ (E n j).support, ∀ b ∈ (A n).support, rayBandGrade (u i) a ≠ rayBandGrade (u i) b := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases no : some i ≠ exception j
    · have ex : ∃ p, v j p ≠ ray i p := by
        by_contra h
        push Not at h
        exact off i j no (funext h)
      obtain ⟨p,hp⟩ := ex
      have impossible : (v j p-0)*(∑ q : S, w q*u i q) ≠
          (u i p : ℝ)*((∑ q : S, w q*v j q)-∑ _q : S, w _q*0) := by
        intro e
        apply hp
        apply (eq_div_iff (mass i).ne').mpr
        rw [vone] at e
        simpa using e
      exact (rayGradeSetsEventuallyDistinct (u i) (fun n => (E n j).support)
        (fun n => (A n).support) T (v j) 0 w (groups j) numerator
        ⟨p,impossible⟩).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (no h).elim)
  filter_upwards [pairs,numer] with n pair num
  have div (j : J) (i : I) (no : some i ≠ exception j) :
      (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K) ∣ E n j := by
    let P (i : I) : MvPolynomial S K := Polynomial.aeval (rayMonomial S (u i)) (d i)
    let rest := ∑ k ∈ univ.erase j, E n k
    have decomposed : D = P i * ∏ l ∈ univ.erase i, P l :=
      product.trans (mul_prod_erase univ P (mem_univ i)).symm
    have e : A n = P i*((∏ l ∈ univ.erase i, P l)*U n) + E n j + rest := by
      rw [identity,decomposed,mul_assoc,← sum_erase_add _ _ (mem_univ j)]
      change _ + (rest + E n j) = _
      abel
    apply isolatedBandGradesDvd (rayBandGrade (u i))
      (fun g => ∃ a ∈ (E n j).support, rayBandGrade (u i) a = g)
      _ _ _ _ _ e (rayFactorZeroGrade _ _ (rayBandGradeSelf _) _)
    · rintro b hb ⟨a,ha,eq⟩
      exact num i j no a ha b hb eq
    · rintro b hb ⟨a,ha,eq⟩
      obtain ⟨k,hk,hb'⟩ := mem_biUnion.mp (support_sum hb)
      exact pair i j k (mem_erase.mp hk).1.symm a ha b hb' eq
    · exact fun a ha => ⟨a,ha,rfl⟩
  apply binomialBandMembership S u d nonzero unit D (U n) (B n) norm product coprime
    (E n) exception div
  rw [equation,identity]

/-- The binomial case contradicts a sequence of genuinely mixed rows.
The hypotheses are the ray factorization of the fixed denominator
and the actual clustered identities. -/
theorem binomialBandContradiction {I J : Type} [Fintype I] [Fintype J]
    (S : Alphabet) [Nonempty (↥S)] (u : I → S →₀ ℕ) (d : I → Polynomial K)
    (nonzero : ∀ i, u i ≠ 0) (unit : ∀ i, (d i).coeff 0 = 1)
    (w : S → ℝ) (mass : ∀ i, 0 < ∑ q : S, w q * u i q)
    (rayDistinct : Function.Injective (fun i p => (u i p : ℝ)/(∑ q : S, w q*u i q)))
    (D : MvPolynomial S K) (norm : constantCoeff D = 1)
    (product : D = ∏ i, (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K))
    (coprime : Pairwise fun i j => IsRelPrime
      (Polynomial.aeval (rayMonomial S (u i)) (d i) : MvPolynomial S K)
      (Polynomial.aeval (rayMonomial S (u j)) (d j) : MvPolynomial S K))
    (T : ℕ → ℝ) (large : Tendsto T atTop atTop)
    (v : J → S → ℝ) (distinct : Function.Injective v)
    (vone : ∀ j, (∑ p : S, w p*v j p) = 1)
    (A : ℕ → MvPolynomial S K) (B : ℕ → RowRing S)
    (H : ℕ) (height : ∀ n, (A n).totalDegree ≤ H)
    (equation : ∀ n, (D : RowRing S)*B n = (A n : RowRing S))
    (cluster : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∃ (U : MvPolynomial S K) (E : J → MvPolynomial S K),
        A n = D*U + ∑ j, E j ∧ ∀ j a, a ∈ (E j).support →
           dist (fun p : S => (a p : ℝ)/T n) (v j) < ε)
    (mixed : ∀ n, B n ∉ rayOperators S) : False := by
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let Accept (m n : ℕ) (pair : MvPolynomial S K × (J → MvPolynomial S K)) :=
    A n = D*pair.1 + ∑ j, pair.2 j ∧ ∀ j a, a ∈ (pair.2 j).support →
      dist (fun p : S => (a p : ℝ)/T n) (v j) < r m
  have data (m : ℕ) : ∀ᶠ n in atTop, ∃ p, Accept m n p := by
    exact (cluster (r m) (by unfold r; positivity)).mono fun n ⟨U,E,hU,hE⟩ =>
      ⟨(U,E),hU,hE⟩
  obtain ⟨φ,W,mono,valid⟩ := diagonalBandWitnesses Accept data
  have tends : Tendsto (T ∘ φ) atTop atTop := large.comp mono.tendsto_atTop
  have error : Tendsto (fun n => (H : ℝ)/T (φ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tends
  have radius : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have numerator : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b ∈ (A (φ n)).support,
      dist (fun p : S => (b p : ℝ)/T (φ n)) 0 < ε := by
    intro ε hp
    filter_upwards [tends.eventually_ge_atTop (1:ℝ),error.eventually_lt_const hp] with n pos small
    intro b hb
    have hT : 0 < T (φ n) := zero_lt_one.trans_le pos
    refine lt_of_le_of_lt ((dist_pi_le_iff (div_nonneg (Nat.cast_nonneg _) hT.le)).mpr ?_) small
    intro i
    change dist ((b i : ℝ)/T (φ n)) 0 ≤ (H:ℝ)/T (φ n)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hT.le)]
    apply div_le_div_of_nonneg_right _ hT.le
    exact_mod_cast ((le_degreeOf_of_mem_support i hb).trans
      ((degreeOf_le_totalDegree (A (φ n)) i).trans (height (φ n))))
  have groups (j : J) : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ∈ ((W n).2 j).support,
      dist (fun p : S => (a p : ℝ)/T (φ n)) (v j) < ε := by
    intro ε hp
    exact (radius.eventually_lt_const hp).mono fun n hn a ha => ((valid n).2 j a ha).trans hn
  have done := binomialBandEventuallyRay S u d nonzero unit w mass rayDistinct D norm
    product coprime (T ∘ φ) v distinct vone (A ∘ φ) (fun n => (W n).1) (B ∘ φ)
    (fun n => (W n).2) numerator groups (fun n => equation (φ n)) (fun n => (valid n).1)
  obtain ⟨n,h⟩ := done.exists
  exact mixed (φ n) h

/-- The nonzero combinations supplied by rank failure are genuinely
mixed under the exact independence hypothesis of the band assertion. -/
theorem independentBandCombinationNotRay {I : Type} [Fintype I] (S : Alphabet)
    (B : I → RowRing S) (independent : LinearIndependent K ((rayOperators S).mkQ ∘ B))
    (c : I → K) (nonzero : c ≠ 0) : (∑ i, c i • B i) ∉ rayOperators S := by
  intro inside
  apply nonzero
  funext i
  have zero : (rayOperators S).mkQ (∑ i, c i • B i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr inside
  exact Fintype.linearIndependent_iff.mp independent c (by simpa using zero) i

end ArticleI.Manuscript
