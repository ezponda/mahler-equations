import CandidateI.Thin.TraceTest
import CandidateI.Width

/-!
# Remark 9.4 (`thinscope`) (2), through a common denominator of dimension at most two

If a list of symbols has a common denominator `Q`, `Q(0) = 1`, `Q B_{i,Θ}` polynomial, whose
exponents span a `ℚ`-space of dimension at most two, then the trace at every prime that occurs in `Q`
has at most one point (`trace_point_of_dim`). So the trace at some prime has at most one point
(`exists_trace_point_of_dim`) and is finite (`exists_finite_trace_of_dim`). Route: for `e₀ ∈ supp Q`
with `e₀(p) ≠ 0`, the exponents of `Q` with vanishing `p`-entry lie on one ray, so they are the
multiples `n v` of a primitive `v` (`ray_of_dim`); then `TraceTest.trace_sub` applies.
The point is `x(v)`. The remark writes it as `x(b')`, from the form `s = w b^r b'^k` of the supported
dilations; for supports in that form see `Scope.trace_two_bases`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Thin.Scope2
noncomputable section

variable {S : Alphabet}

/-- The argument of `trace_finite_of_monomial`, with the exponents of `Q` with vanishing `p`-entry
given as multiples of one vector. -/
theorem trace_finite_of_ray (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    (den : ∀ i j, ∃ (N Q : MvPolynomial S K), constantCoeff Q = 1 ∧
      (Q : RowRing S) * A i j = N ∧ ∃ v : S →₀ ℕ, v ⟨p, hp⟩ = 0 ∧
        ∀ e, Q.coeff e ≠ 0 → e ⟨p, hp⟩ = 0 → ∃ n : ℕ, e = n • v) :
    (trace A p).Finite := by
  set pS : S := ⟨p, hp⟩
  choose N Q one eq v hvp hQ using den
  have reg : ∀ i j, RegularOperator S (A i j) := fun i j => ⟨N i j, Q i j, one i j, eq i j⟩
  let ι := {x : I × L // v x.1 x.2 ≠ 0}
  let C₀ : I × L → ℕ := fun x => max (N x.1 x.2).totalDegree (Q x.1 x.2).totalDegree
  let C : ℝ := 1 + ∑ x : I × L, (C₀ x : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hC₀ : ∀ x, (C₀ x : ℝ) ≤ C := fun x =>
    (single_le_sum (f := fun x => (C₀ x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ x)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine trace_finite hs A reg hp (ι := ι) (fun k => v k.val.1 k.val.2) (fun k => k.property)
    (fun k => hvp _ _) hC fun i j a ha => ?_
  obtain ⟨m, w, hw, hws⟩ := good_of_denominator pS (one i j) (eq i j) (v i j) (hQ i j) a ha
  have hb : (size w : ℝ) ≤ C * (1 + a pS) := by
    have h1 : (size w : ℝ) ≤ (C₀ (i, j) : ℝ) * (1 + a pS) := by exact_mod_cast hws
    exact h1.trans (mul_le_mul_of_nonneg_right (hC₀ (i, j)) (by positivity))
  by_cases hv : v i j = 0
  · left
    rw [hw, hv, smul_zero, zero_add]
    exact hb
  · right
    exact ⟨⟨(i, j), hv⟩, m, w, hw, hb⟩

/-- Two vectors with vanishing `p`-entry in a space of dimension at most two that contains a vector
with nonzero `p`-entry are proportional. -/
theorem proportional {V : Submodule ℚ (S → ℚ)} (hd : Module.finrank ℚ V ≤ 2) (pS : S)
    {x y z : S → ℚ} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hxp : x pS ≠ 0) (hyp : y pS = 0)
    (hzp : z pS = 0) {l : S} (hyl : y l ≠ 0) : y l • z = z l • y := by
  by_contra hne
  set w : S → ℚ := y l • z - z l • y with hwdef
  have hw : w ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  have hwV : w ∈ V := V.sub_mem (V.smul_mem _ hz) (V.smul_mem _ hy)
  have hwp : w pS = 0 := by simp [hwdef, hyp, hzp]
  have hwl : w l = 0 := by simp [hwdef]; ring
  let b : Fin 3 → (S → ℚ) := ![x, y, w]
  have li : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have h1 := congrFun hc pS
    have h2 := congrFun hc l
    simp [b, hyp, hwp, hwl] at h1 h2
    have c0 : c 0 = 0 := by
      rcases h1 with h | h
      · exact h
      · exact absurd h hxp
    rw [c0, zero_mul, zero_add] at h2
    have c1 : c 1 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hyl
    have h3 : c 2 • w = 0 := by
      simpa [b, c0, c1] using hc
    have c2 : c 2 = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h hw
    intro i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
  have hsub : Submodule.span ℚ (Set.range b) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact hwV
  have h3 : Module.finrank ℚ (Submodule.span ℚ (Set.range b)) = 3 := by
    rw [finrank_span_eq_card li, Fintype.card_fin]
  have := Submodule.finrank_mono hsub
  omega

/-- **The exponents of `Q` with vanishing `p`-entry lie on one ray.** -/
theorem ray_of_dim {Q : MvPolynomial S K}
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2)
    (pS : S) {e₀ : S →₀ ℕ} (he₀ : e₀ ∈ Q.support) (hp0 : e₀ pS ≠ 0) :
    ∃ v : S →₀ ℕ, v pS = 0 ∧ ∀ e ∈ Q.support, e pS = 0 → ∃ n : ℕ, e = n • v := by
  by_cases hZ : ∃ e₁ ∈ Q.support, e₁ pS = 0 ∧ e₁ ≠ 0
  swap
  · refine ⟨0, rfl, fun e he hep => ⟨0, ?_⟩⟩
    by_contra hne
    exact hZ ⟨e, he, hep, by simpa using hne⟩
  obtain ⟨e₁, he₁, he₁p, he₁0⟩ := hZ
  obtain ⟨l₁, hl₁⟩ := Finsupp.ne_iff.mp he₁0
  have hl₁' : e₁ l₁ ≠ 0 := by simpa using hl₁
  have mem : ∀ e ∈ Q.support, Width.vec e ∈
      Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ))) := fun e he =>
    Submodule.subset_span ⟨e, he, rfl⟩
  -- proportionality in `ℕ`
  have key : ∀ e ∈ Q.support, e pS = 0 → e₁ l₁ • e = e l₁ • e₁ := by
    intro e he hep
    have h := proportional hd pS (mem e₀ he₀) (mem e₁ he₁) (mem e he)
      (by simpa [Width.vec] using hp0) (by simp [Width.vec, he₁p]) (by simp [Width.vec, hep])
      (l := l₁) (by simpa [Width.vec] using hl₁')
    ext l
    have := congrFun h l
    simp only [Width.vec, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact_mod_cast this
  -- the primitive vector
  set d : ℕ := (Finset.univ : Finset S).gcd fun l => e₁ l with hd'
  have hdvd : ∀ l, d ∣ e₁ l := fun l => Finset.gcd_dvd (Finset.mem_univ l)
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => hl₁' (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd l₁))
  let v : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => e₁ l / d
  have hv : ∀ l, v l = e₁ l / d := fun l => rfl
  have hgcd : (Finset.univ : Finset S).gcd (fun l => v l) = 1 := by
    simp only [hv]
    exact Finset.gcd_div_eq_one (Finset.mem_univ l₁) hl₁'
  have he₁v : ∀ l, e₁ l = d * v l := fun l => by rw [hv, Nat.mul_div_cancel' (hdvd l)]
  have hvl₁ : v l₁ ≠ 0 := fun h0 => hl₁' (by rw [he₁v, h0, mul_zero])
  refine ⟨v, by rw [hv, he₁p, Nat.zero_div], fun e he hep => ?_⟩
  have hk := key e he hep
  -- `v l₁ * e l = e l₁ * v l` for every `l`
  have hk' : ∀ l, v l₁ * e l = e l₁ * v l := fun l => by
    have := DFunLike.congr_fun hk l
    simp only [Finsupp.smul_apply, smul_eq_mul, he₁v] at this
    have h2 : d * (v l₁ * e l) = d * (e l₁ * v l) := by
      calc d * (v l₁ * e l) = d * v l₁ * e l := by ring
        _ = e l₁ * (d * v l) := this
        _ = d * (e l₁ * v l) := by ring
    exact Nat.eq_of_mul_eq_mul_left hdpos h2
  have hdiv : v l₁ ∣ e l₁ := by
    have h1 : v l₁ ∣ (Finset.univ : Finset S).gcd (fun l => e l₁ * v l) :=
      Finset.dvd_gcd fun l _ => ⟨e l, (hk' l).symm⟩
    rw [Finset.gcd_mul_left, normalize_eq, hgcd, mul_one] at h1
    exact h1
  obtain ⟨n, hn⟩ := hdiv
  refine ⟨n, ?_⟩
  ext l
  have h1 := hk' l
  rw [hn, mul_assoc] at h1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hvl₁) h1

/-- If the exponents of a common denominator `Q` with vanishing `p`-entry are multiples of one
vector, the trace at `p` has at most one point. -/
theorem trace_subsingleton_of_ray (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N) (v : S →₀ ℕ)
    (hvp : v ⟨p, hp⟩ = 0) (hQ : ∀ e, Q.coeff e ≠ 0 → e ⟨p, hp⟩ = 0 → ∃ n : ℕ, e = n • v) :
    (trace A p).Subsingleton := by
  set pS : S := ⟨p, hp⟩
  choose N eq using num
  have reg : ∀ i j, RegularOperator S (A i j) := fun i j => ⟨N i j, Q, one, eq i j⟩
  let C₀ : I × L → ℕ := fun x => max (N x.1 x.2).totalDegree Q.totalDegree
  let C : ℝ := 1 + ∑ x : I × L, (C₀ x : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hC₀ : ∀ x, (C₀ x : ℝ) ≤ C := fun x =>
    (single_le_sum (f := fun x => (C₀ x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ x)).trans
      (le_add_of_nonneg_left zero_le_one)
  have sub := trace_sub hs A reg hp (ι := {_u : Unit // v ≠ 0}) (fun _ => v) (fun k => k.property)
    (fun _ => hvp) hC fun i j a ha => by
      obtain ⟨m, w, hw, hws⟩ := good_of_denominator pS one (eq i j) v hQ a ha
      have hb : (size w : ℝ) ≤ C * (1 + a pS) := by
        have h1 : (size w : ℝ) ≤ (C₀ (i, j) : ℝ) * (1 + a pS) := by exact_mod_cast hws
        exact h1.trans (mul_le_mul_of_nonneg_right (hC₀ (i, j)) (by positivity))
      by_cases hv : v = 0
      · left
        rw [hw, hv, smul_zero, zero_add]
        exact hb
      · right
        exact ⟨⟨(), hv⟩, m, w, hw, hb⟩
  refine Set.Subsingleton.anti ?_ sub
  rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
  rfl

/-- **Remark 9.4 (2)**: let `Q` be a common denominator, `Q(0) = 1`, whose exponents span at most two
dimensions, and let the prime `p` occur in `Q`. Then the trace at `p` has at most one point. -/
theorem trace_point_of_dim (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2)
    (pS : S) {e₀ : S →₀ ℕ} (he₀ : e₀ ∈ Q.support) (hp0 : e₀ pS ≠ 0) :
    (trace A pS.val).Subsingleton := by
  obtain ⟨v, hvp, hv⟩ := ray_of_dim hd pS he₀ hp0
  exact trace_subsingleton_of_ray hs A pS.2 Q one num v hvp fun e he hep =>
    hv e (MvPolynomial.mem_support_iff.mpr he) hep

/-- **Remark 9.4 (2), common denominator of dimension at most two**: the trace at some prime has at
most one point. -/
theorem exists_trace_point_of_dim (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ (trace A p).Subsingleton := by
  by_cases hS : S.Nonempty
  swap
  · refine ⟨2, Nat.prime_two, fun x _ y _ => ?_⟩
    funext l
    exact absurd ⟨l.1, l.2⟩ hS
  by_cases hZ : ∃ e₀ ∈ Q.support, e₀ ≠ 0
  · obtain ⟨e₀, he₀, he₀0⟩ := hZ
    obtain ⟨pS, hpS⟩ := Finsupp.ne_iff.mp he₀0
    exact ⟨pS.1, hs _ pS.2, trace_point_of_dim hs A Q one num hd pS he₀ (by simpa using hpS)⟩
  · obtain ⟨p, hp⟩ := hS
    refine ⟨p, hs p hp, trace_subsingleton_of_ray hs A hp Q one num 0 rfl fun e he _ => ⟨0, ?_⟩⟩
    by_contra hne
    exact hZ ⟨e, MvPolynomial.mem_support_iff.mpr he, by simpa using hne⟩

/-- The same with a finite trace, the hypothesis of Theorem 9.2. -/
theorem exists_finite_trace_of_dim (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ (trace A p).Finite := by
  obtain ⟨p, hp, h⟩ := exists_trace_point_of_dim hs A Q one num hd
  exact ⟨p, hp, h.finite⟩

end
end CandidateI.Thin.Scope2
