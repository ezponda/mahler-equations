import CandidateII.Joint.LongMain
import CandidateII.Bridge.FixedParameter
import Core.Solution
import Core.Head161

/-!
# A fixed second parameter

Article II, Section 4.5, paragraph "A fixed second parameter". At some indices `c` all selected nodes have the same
second parameter `w₀ ∈ ℓℤ_(ℓ)`, and only the derivatives with `s = 0` are observed there. Then both conclusions of the
Main Theorem hold without `D̄_c ≠ 0` and the pair of (R2)(a) at these indices.

`S` is the set of the other indices. The proof replaces the data at an index `c ∉ S` by `A_c + w₀ D_c` in the
places of `A_c` and `D_c`, and `w₀` by zero. The new data satisfy the hypotheses of the Main Theorem: the reductions of
`A_c` and `A_c + w₀ D_c` agree, and `σu - u = 1` has no solution in `C(X)` (`Bridge.sig_sub_ne_one`). The
derivatives with `s = 0` do not change.

Difference: `w₀` is rational here. The text allows an algebraic `w₀` with `ȷ(w₀) ∈ ℓℤ_ℓ`; for an irrational
one the polynomial `A_c + w₀ D_c` is not among the data, which have rational coefficients.

Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Fixed
open II105 II106
open scoped Classical

variable {l q : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

section Reduction

omit hp in
theorem good_shift {A D : Polynomial ℚ} (hA : good l A) (hD : good l D) {w : ℚ} (hw : w.den.Coprime l) :
    good l (A + Polynomial.C w * D) := by
  intro n
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  refine Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _) (Nat.Coprime.mul_left (hA n) ?_)
  exact Nat.Coprime.of_dvd_left (Rat.mul_den_dvd _ _) (Nat.Coprime.mul_left hw (hD n))

/-- A rational number in `ℓℤ_ℓ` has denominator prime to `ℓ` and numerator divisible by `ℓ`. -/
theorem den_num_of_norm {w : ℚ} (h : ‖(w : ℚ_[l])‖ < 1) : w.den.Coprime l ∧ (l : ℤ) ∣ w.num := by
  have e : ((w.num : ℤ) : ℚ_[l]) = w * w.den := by exact_mod_cast (Rat.mul_den_eq_num w).symm
  have h1 : ‖((w.num : ℤ) : ℚ_[l])‖ < 1 := by
    rw [e, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt h
    simpa using Padic.norm_int_le_one (p := l) (w.den : ℤ)
  have h2 := Padic.norm_intCast_lt_one_iff.mp h1
  refine ⟨((hp.out.coprime_iff_not_dvd).mpr fun hd => ?_).symm, h2⟩
  have h3 : l ∣ Nat.gcd w.num.natAbs w.den := Nat.dvd_gcd (Int.natCast_dvd.mp h2) hd
  rw [w.reduced.gcd_eq_one] at h3
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp h3)

/-- `A` and `A + w D` have the same reduction if `w ∈ ℓℤ_(ℓ)`. -/
theorem red_shift {C : Type} [Field C] [CharP C l] {A D : Polynomial ℚ} (hA : good l A) (hD : good l D)
    {w : ℚ} (hw : w.den.Coprime l) (hw' : (l : ℤ) ∣ w.num) :
    red C (A + Polynomial.C w * D) = red C A := by
  have cast {n : ℕ} (h : n.Coprime l) : (n : C) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp h.symm
  ext n
  have hy := good_shift hA hD hw n
  rw [II161.redCoeff, II161.redCoeff]
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul] at hy ⊢
  have ha := hA n
  have hd := hD n
  generalize A.coeff n = a at *
  generalize D.coeff n = d at *
  have h1 (x : ℚ) : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have E : ((a + w * d).num * a.den * (w.den * d.den) : ℤ) =
      (a + w * d).den * (a.num * (w.den * d.den) + w.num * d.num * a.den) := by
    have h2 : (((a + w * d).num : ℚ) * a.den * (w.den * d.den)) =
        (a + w * d).den * ((a.num : ℚ) * (w.den * d.den) + w.num * d.num * a.den) := by
      rw [h1 (a + w * d), h1 a, h1 w, h1 d]
      ring
    exact_mod_cast h2
  have E' := congrArg (Int.cast : ℤ → C) E
  push_cast at E'
  rw [(CharP.intCast_eq_zero_iff C l _).mpr hw', zero_mul, zero_mul, add_zero] at E'
  rw [div_eq_div_iff (cast hy) (cast ha)]
  apply mul_right_cancel₀ (mul_ne_zero (cast hw) (cast hd))
  linear_combination E'

end Reduction

section Data
variable {K : Type} [Field K] [CharZero K]
variable (S : I → Prop) (t : Data l q I G) (N : I → Set (K × K)) (w : I → ℚ)

/-- The data with `A_c + w₀ D_c` in the places of `A_c` and `D_c` at the indices outside `S`. -/
def shift (hw : ∀ i, ¬ S i → (w i).den.Coprime l) : Data l q I G :=
  { t with
    A := fun i => if S i then t.A i else t.A i + Polynomial.C (w i) * t.D i
    D := fun i => if S i then t.D i else t.A i + Polynomial.C (w i) * t.D i
    ok := fun i => by
      by_cases h : S i
      · simpa only [h, ite_true] using t.ok i
      · have h1 := good_shift (t.ok i).1 (t.ok i).2.2.1 (hw i h)
        simp only [h, ite_false]
        exact ⟨h1, (t.ok i).2.1, h1, (t.ok i).2.2.2⟩ }

/-- The node `(v, w₀)` becomes `(v, 0)` at the indices outside `S`. -/
def node (i : I) (x : K × K) : K × K := if S i then x else (x.1, 0)

def nodes' (i : I) : Set (K × K) := node S i '' N i

def blockMap (b : Block N) : Block (nodes' S N) :=
  ⟨b.1, node S b.1 b.2.val, Set.mem_image_of_mem _ b.2.property⟩

def indexMap (z : Index q G N) : Index q G (nodes' S N) := ⟨⟨blockMap S N z.val.1, z.val.2⟩, z.property⟩

/-- The observed coordinates: `s = 0` at the indices outside `S`. -/
def Observed (z : Index q G N) : Prop := S z.val.1.1 ∨ z.val.2.2.2.2.2 = 0

variable {S t N w}

theorem indexMap_injective (fixed : ∀ i, ¬ S i → ∀ x ∈ N i, x.2 = algebraMap ℚ K (w i)) :
    Function.Injective (indexMap (q := q) (G := G) S N) := by
  rintro ⟨⟨⟨i, ⟨x, hx⟩⟩, g, n, j, r, s⟩, h⟩ ⟨⟨⟨i', ⟨x', hx'⟩⟩, g', n', j', r', s'⟩, h'⟩ e
  have e1 : i = i' := congrArg (fun z : Index q G (nodes' S N) => z.val.1.1) e
  subst i'
  have e2 : node S i x = node S i x' := congrArg (fun z : Index q G (nodes' S N) => z.val.1.2.val) e
  have e3 : x = x' := by
    unfold node at e2
    by_cases hS : S i
    · simpa only [hS, ite_true] using e2
    · simp only [hS, ite_false] at e2
      exact Prod.ext (Prod.ext_iff.mp e2).1 ((fixed i hS x hx).trans (fixed i hS x' hx').symm)
  subst x'
  have e4 := eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val e)).2
  change (g, n, j, r, s) = (g', n', j', r', s') at e4
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e4
  rfl

section Rows

omit [CharZero K] in
theorem shifted_second (b : Block N) (g : G b.1) (n i r s : ℕ) (u : Index q G N)
    (hu : u.val.2.2.2.2.2 ≠ s) : (shifted N b g (q := q) n i r s).2 u = 0 := by
  unfold shifted
  split
  · rw [coordinate, Finsupp.single_apply, ite_eq_right]
    exact fun e => hu (congrArg (fun v : Index q G N => v.val.2.2.2.2.2) e.symm)
  · rfl

omit hp in
theorem row_second (α : K) (h : ℕ) (z u : Index q G N) (hz : z.val.2.2.2.2.2 = 0)
    (hu : u.val.2.2.2.2.2 ≠ 0) : (row t N α h z).2 u = 0 := by
  rcases z with ⟨⟨b, g, n, j, r, s⟩, hn, hc⟩
  obtain rfl : s = 0 := hz
  simp only [row, Prod.snd_add, zero_add]
  apply II107.sumAt
  intro d _
  apply II107.sumAt
  intro i _
  have h0 (n i r : ℕ) : (shifted N b g (q := q) n i r 0).2 u = 0 := shifted_second b g n i r 0 u hu
  split_ifs <;> simp [Finsupp.smul_apply, h0]

/-- The equations of the observed coordinates involve only observed coordinates. -/
theorem closed_observed (α : K) : Closed t N α (Observed S N) := by
  intro h z hz a ha
  have hb : a.val.1 = z.val.1 := by
    by_contra hne
    exact ha (II107.rowOff t α h z a hne)
  rcases hz with hz | hz
  · left
    rw [hb]
    exact hz
  · right
    by_contra hs
    exact ha (row_second α h z a hz hs)

end Rows

variable {hw : ∀ i, ¬ S i → (w i).den.Coprime l}

omit hp in
theorem weight_shift (fixed : ∀ i, ¬ S i → ∀ x ∈ N i, x.2 = algebraMap ℚ K (w i)) (b : Block N) (d : ℕ) :
    weight (shift S t w hw) (blockMap S N b).1 (blockMap S N b).2.val d = weight t b.1 b.2.val d := by
  change weight (shift S t w hw) b.1 (node S b.1 b.2.val) d = _
  by_cases hS : S b.1
  · simp only [weight, node, shift, hS, ite_true]
  · have h2 := fixed b.1 hS _ b.2.property
    by_cases h1 : d = 1
    · simp [weight, node, shift, hS, h1, h2, liftP]
    · simp only [weight, node, shift, hS, h1, ite_false]

omit hp in
theorem pivot_shift (fixed : ∀ i, ¬ S i → ∀ x ∈ N i, x.2 = algebraMap ℚ K (w i)) {α : K} {H : ℕ}
    {b : Block N} (h : pivot t N α H b) :
    pivot (shift S t w hw) (nodes' S N) α H (blockMap S N b) := by
  intro i
  obtain ⟨d, ⟨h1, h2, f, h3, h4⟩, h5⟩ := h i
  have e (d : ℕ) := weight_shift (t := t) (hw := hw) fixed b d
  refine ⟨d, ⟨h1, fun h0 => h2 ((e d).symm.trans h0), f, h3,
    fun d' hd' h0 => h4 d' hd' fun h6 => h0 ((e d').trans h6)⟩, fun n hn hc => ?_⟩
  rw [e d]
  exact h5 n hn hc

section Solutions

/-- `F(V,W,x) ↦ F(V,0,x)`. -/
def trunc : Germ K →+* Germ K := PowerSeries.C.comp PowerSeries.constantCoeff

theorem trunc_constP (P : Polynomial ℚ) : trunc (constP K P) = constP K P := by
  simp [trunc, constP]

omit [CharZero K] in
theorem trunc_subst (n : ℕ) (f : Germ K) : trunc (II106.subst n f) = II106.subst n (trunc f) := by
  unfold II106.subst
  split
  · simp only [trunc, expandParameters, RingHom.comp_apply, PowerSeries.map_C]
    congr 1
  · exact map_zero _

omit [CharZero K] in
theorem hasse_trunc (r : ℕ) (f : Germ K) : hassePair r 0 (trunc f) = hassePair r 0 f := by
  simp [hassePair, trunc]

omit [CharZero K] in
theorem hasse_trunc_succ (r s : ℕ) (f : Germ K) : hassePair r (s + 1) (trunc f) = 0 := by
  simp [hassePair, trunc]

omit hp in
/-- A ring endomorphism that commutes with the substitutions takes solutions to solutions of the equation
with the transformed coefficients. -/
theorem solves_map {t t' : Data l q I G} {i : I} {x x' : K × K} {g : G i} {f : Germ K} (φ : Germ K →+* Germ K)
    (h : solves t i x g f) (h0 : ∀ r s, PowerSeries.coeff 0 (hassePair r s (φ f)) = 0)
    (hP : ∀ P, φ (constP K P) = constP K P) (hsub : ∀ n f, φ (II106.subst n f) = II106.subst n (φ f))
    (hbranch : ∀ d, φ (branch t i x d) = branch t' i x' d) (more : t'.more i = t.more i)
    (hp : t'.p i g = t.p i g) (ha : t'.a i g = t.a i g) (hb : t'.b i g = t.b i g) :
    solves t' i x' g (φ f) := by
  refine ⟨h0, ?_⟩
  have e := congrArg φ h.2
  simp only [map_mul, map_sub, map_sum, hP, hbranch, hsub] at e
  unfold alphabet at e ⊢
  rw [more, ha, hb, hp]
  exact e

/-- The data with `D = 0`. -/
def zeroD (t : Data l q I G) : Data l q I G :=
  { t with
    D := fun _ => 0
    ok := fun i => ⟨(t.ok i).1, (t.ok i).2.1, fun n => by simp, (t.ok i).2.2.2⟩ }

omit hp in
/-- `F(V,0,x)` solves the equation in which the coefficient of `W` has been omitted. -/
theorem solves_trunc {t t' : Data l q I G} {i : I} {x x' : K × K} {g : G i} {f : Germ K}
    (h : solves t i x g f) (hweight : ∀ d, weight (zeroD t') i x' d = weight t i x d)
    (hB : t'.B i = t.B i) (more : t'.more i = t.more i)
    (hp : t'.p i g = t.p i g) (ha : t'.a i g = t.a i g) (hb : t'.b i g = t.b i g) :
    solves (zeroD t') i x' g (trunc f) := by
  refine solves_map trunc h ?_ trunc_constP trunc_subst ?_ more hp ha hb
  · intro r s
    cases s with
    | zero => rw [hasse_trunc]; exact h.1 r 0
    | succ s => rw [hasse_trunc_succ, map_zero]
  · intro d
    have hz : constP K ((zeroD t').D i) = 0 := by simp [zeroD, constP, liftP]
    have hB' : (zeroD t').B i = t.B i := hB
    unfold branch
    rw [hweight, hB', hz]
    by_cases h1 : d = 1
    · simp [trunc, h1]
    · by_cases h2 : d = l
      · simp [trunc, h2, h2 ▸ h1, constP]
      · simp [trunc, h1, h2]

/-- The derivatives with `s = 0`, and all derivatives at the indices of `S`, are the same for both data. -/
theorem hasse_eq (hq : 2 ≤ q) (fixed : ∀ i, ¬ S i → ∀ x ∈ N i, x.2 = algebraMap ℚ K (w i)) (b : Block N)
    (g : G b.1) {f f' : Germ K} (hf : solves t b.1 b.2.val g f)
    (hf' : solves (shift S t w hw) (blockMap S N b).1 (blockMap S N b).2.val g f') (r s : ℕ)
    (hs : S b.1 ∨ s = 0) : hassePair r s f = hassePair r s f' := by
  have e (d : ℕ) := weight_shift (t := t) (hw := hw) fixed b d
  by_cases hS : S b.1
  · have h1 : solves (shift S t w hw) (blockMap S N b).1 (blockMap S N b).2.val g f := by
      refine solves_map (t := t) (RingHom.id _) hf hf.1 (fun _ => rfl) (fun _ _ => rfl) (fun d => ?_)
        rfl rfl rfl rfl
      have hD : (shift S t w hw).D (blockMap S N b).1 = t.D b.1 := by
        change (if S b.1 then _ else _) = _
        exact ite_eq_left hS
      have hB : (shift S t w hw).B (blockMap S N b).1 = t.B b.1 := rfl
      unfold branch
      rw [e d, hD, hB]
      rfl
    rw [(II107.unique _ _ _ g hq).unique h1 hf']
  · obtain rfl : s = 0 := hs.resolve_left hS
    have h0 (d : ℕ) : weight (zeroD (shift S t w hw)) (blockMap S N b).1 (blockMap S N b).2.val d =
        weight (shift S t w hw) (blockMap S N b).1 (blockMap S N b).2.val d := by
      have h2 : (blockMap S N b).2.val.2 = 0 := by
        change (node S b.1 b.2.val).2 = 0
        simp only [node, hS, ite_false]
      unfold weight
      rw [h2]
      simp [zeroD]
    have h1 : solves (zeroD (shift S t w hw)) (blockMap S N b).1 (blockMap S N b).2.val g (trunc f) :=
      solves_trunc hf (fun d => (h0 d).trans (e d)) rfl rfl rfl rfl rfl
    have h2 : solves (zeroD (shift S t w hw)) (blockMap S N b).1 (blockMap S N b).2.val g (trunc f') :=
      solves_trunc hf' h0 rfl rfl rfl rfl rfl
    have h3 := (II107.unique _ _ _ g hq).unique h1 h2
    rw [← hasse_trunc r f, ← hasse_trunc r f', h3]

theorem valAt_shift {Ω : Type} [NormedField Ω] [Algebra K Ω] (hq : 2 ≤ q)
    (fixed : ∀ i, ¬ S i → ∀ x ∈ N i, x.2 = algebraMap ℚ K (w i))
    {F : ∀ b : Block N, G b.1 → Germ K} {F' : ∀ b : Block (nodes' S N), G b.1 → Germ K}
    (hF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hF' : ∀ b g, solves (shift S t w hw) b.1 b.2.val g (F' b g)) (α : K) (H : ℕ) (z : Index q G N)
    (hz : Observed S N z) :
    II181.valAt (nodes' S N) Ω α F' H (indexMap S N z) = II181.valAt N Ω α F H z := by
  rcases z with ⟨⟨b, g, n, j, r, s⟩, h⟩
  have h1 := hasse_eq hq fixed b g (hF b g) (hF' (blockMap S N b) g) r s hz
  change ∑' k : ℕ, algebraMap K Ω (PowerSeries.coeff k
      (theta^[j] (hassePair r s (F' (blockMap S N b) g)))) * (algebraMap K Ω α) ^ (q ^ H * n * k) =
    ∑' k : ℕ, algebraMap K Ω (PowerSeries.coeff k
      (theta^[j] (hassePair r s (F b g)))) * (algebraMap K Ω α) ^ (q ^ H * n * k)
  rw [h1]

end Solutions

/-- The hypotheses of the variant imply those of the Main Theorem for the new data. -/
theorem tests_shift {C : Type} [Field C] [CharP C l] (hq : 2 ≤ q) (h : Bridge.testsAt S C t)
    (hw' : ∀ i, ¬ S i → (l : ℤ) ∣ (w i).num) : tests C (shift S t w hw) := by
  have h1 := Bridge.tests_swapAt hq h
  have eA (i : I) : red C ((shift S t w hw).A i) = red C ((Bridge.swapAt S t).A i) := by
    change red C (if S i then t.A i else t.A i + Polynomial.C (w i) * t.D i) = red C (t.A i)
    split
    · rfl
    · rename_i hS
      exact red_shift (t.ok i).1 (t.ok i).2.2.1 (hw i hS) (hw' i hS)
  have eD (i : I) : red C ((shift S t w hw).D i) = red C ((Bridge.swapAt S t).D i) := by
    by_cases hS : S i
    · rw [Bridge.swapAt_mem t hS]
      change red C (if S i then t.D i else t.A i + Polynomial.C (w i) * t.D i) = _
      rw [ite_eq_left hS]
    · rw [Bridge.swapAt_not_mem t hS]
      change red C (if S i then t.D i else t.A i + Polynomial.C (w i) * t.D i) = _
      rw [ite_eq_right hS]
      exact red_shift (t.ok i).1 (t.ok i).2.2.1 (hw i hS) (hw' i hS)
  unfold tests divA at h1 ⊢
  simp only [eA, eD]
  exact h1

end Data

section Main
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {ℓ : ℕ} [Fact ℓ.Prime] {S : I → Prop}

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
/-- The common second parameters, chosen in `ℓℤ_(ℓ)`. -/
theorem choose_parameters {L : Type} [NormedField L] [NormedAlgebra ℚ_[ℓ] L] (j : K →+* L)
    {N : I → Set (K × K)} (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (fixed : ∀ c, ¬ S c → ∃ w₀ : ℚ, ∀ x ∈ N c, x.2 = algebraMap ℚ K w₀) :
    ∃ w : I → ℚ, (∀ c, ‖(w c : ℚ_[ℓ])‖ < 1) ∧ ∀ c, ¬ S c → ∀ x ∈ N c, x.2 = algebraMap ℚ K (w c) := by
  have h (c : I) : ∃ w : ℚ, ‖(w : ℚ_[ℓ])‖ < 1 ∧ (¬ S c → ∀ x ∈ N c, x.2 = algebraMap ℚ K w) := by
    by_cases hc : ¬ S c ∧ (N c).Nonempty
    · obtain ⟨hS, x, hx⟩ := hc
      obtain ⟨w, hw⟩ := fixed c hS
      refine ⟨w, ?_, fun _ => hw⟩
      rw [← II108.ratNorm (K := K) j, ← hw x hx]
      exact (permitted c x hx).2
    · exact ⟨0, by simp, fun hS x hx => absurd ⟨hS, x, hx⟩ hc⟩
  choose w h1 h2 using h
  exact ⟨w, h1, h2⟩

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
theorem permitted_nodes {L : Type} [NormedField L] (j : K →+* L) {N : I → Set (K × K)}
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) :
    ∀ c, ∀ x ∈ nodes' S N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1 := by
  rintro c _ ⟨x, hx, rfl⟩
  have h := permitted c x hx
  unfold node
  split
  · exact h
  · exact ⟨h.1, by simp⟩

/-- **A fixed second parameter** (Section 4.5), for the values in `ℂ`. `S` is a set of indices. At the indices outside `S`
the condition `D̄_c ≠ 0` and the pair of (R2)(a) are omitted (`Bridge.testsAt`), all selected nodes have the same second
parameter `w₀`, and only `s = 0` is observed (`Observed`). Both conclusions of the Main Theorem hold for the observed
coordinates (`ConclusionsOn`).

Uses: OpenAI library (through Theorem A.1).
Difference: `w₀` is rational. The text allows an algebraic `w₀` with `ȷ(w₀) ∈ ℓℤ_ℓ`. -/
theorem fixed_second_parameter_complex [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : Bridge.testsAt S (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (fixed : ∀ c, ¬ S c → ∃ w₀ : ℚ, ∀ x ∈ N c, x.2 = algebraMap ℚ K w₀)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1) :
    ConclusionsOn t N ℂ (Observed S N) α F := by
  obtain ⟨w, hw, fix⟩ := choose_parameters (ℓ := ℓ) j permitted fixed
  have hd : ∀ i, ¬ S i → (w i).den.Coprime ℓ := fun i _ => (den_num_of_norm (hw i)).1
  have h1 : tests (AlgebraicClosure (ZMod ℓ)) (shift S t w hd) :=
    tests_shift hq residual fun i _ => (den_num_of_norm (hw i)).2
  choose F' eqF' using fun (b : Block (nodes' S N)) (g : G b.1) =>
    (II107.unique (shift S t w hd) b.1 b.2.val g hq).exists
  obtain ⟨hB, hv⟩ := Long.not_zero_of_nodes (C := AlgebraicClosure (ZMod ℓ)) (t := t)
    (fun i => (residual.1 i).1) permitted
  refine conclusionsOn_of_independence t N ℂ (closed_observed α) hq hqℓ hB hv hα0 hα1 eqF fun H => ?_
  have h2 := Long.independence_complex hq hqℓ (shift S t w hd) (Long.testsLong_of_tests h1) j (nodes' S N)
    (permitted_nodes j permitted) F' eqF' α hα0 hα1 H
  have h3 := h2.comp (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      (⟨indexMap S N u.val, pivot_shift fix u.property.2⟩ :
        II107.Good (shift S t w hd) (nodes' S N) α H))
    (fun u v e => Subtype.ext (indexMap_injective fix (congrArg Subtype.val e)))
  have h4 : (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      II181.valAt N ℂ α F H u.val) = fun u => II181.valAt (nodes' S N) ℂ α F' H (indexMap S N u.val) :=
    funext fun u => (valAt_shift hq fix eqF eqF' α H u.val u.property.1).symm
  have h5 : AlgebraicIndependent K (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      II181.valAt N ℂ α F H u.val) := by
    rw [h4]
    exact h3
  exact h5

/-- **A fixed second parameter** (Section 4.5) at a finite place, as in Remark 4.5.

Uses: OpenAI library (through Theorem A.1).
Difference: `w₀` is rational. The text allows an algebraic `w₀` with `ȷ(w₀) ∈ ℓℤ_ℓ`. -/
theorem fixed_second_parameter_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : Bridge.testsAt S (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (fixed : ∀ c, ¬ S c → ∃ w₀ : ℚ, ∀ x ∈ N c, x.2 = algebraMap ℚ K w₀)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1) :
    ConclusionsOn t N Ω (Observed S N) α F := by
  obtain ⟨w, hw, fix⟩ := choose_parameters (ℓ := ℓ) j permitted fixed
  have hd : ∀ i, ¬ S i → (w i).den.Coprime ℓ := fun i _ => (den_num_of_norm (hw i)).1
  have h1 : tests (AlgebraicClosure (ZMod ℓ)) (shift S t w hd) :=
    tests_shift hq residual fun i _ => (den_num_of_norm (hw i)).2
  choose F' eqF' using fun (b : Block (nodes' S N)) (g : G b.1) =>
    (II107.unique (shift S t w hd) b.1 b.2.val g hq).exists
  obtain ⟨hB, hv⟩ := Long.not_zero_of_nodes (C := AlgebraicClosure (ZMod ℓ)) (t := t)
    (fun i => (residual.1 i).1) permitted
  refine conclusionsOn_of_independence t N Ω (closed_observed α) hq hqℓ hB hv hα0 hα1 eqF fun H => ?_
  have h2 := Long.independence_finite (p := p) hq hqℓ (shift S t w hd) (Long.testsLong_of_tests h1) j
    (nodes' S N) (permitted_nodes j permitted) F' eqF' α hα0 hα1 H
  have h3 := h2.comp (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      (⟨indexMap S N u.val, pivot_shift fix u.property.2⟩ :
        II107.Good (shift S t w hd) (nodes' S N) α H))
    (fun u v e => Subtype.ext (indexMap_injective fix (congrArg Subtype.val e)))
  have h4 : (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      II181.valAt N Ω α F H u.val) = fun u => II181.valAt (nodes' S N) Ω α F' H (indexMap S N u.val) :=
    funext fun u => (valAt_shift hq fix eqF eqF' α H u.val u.property.1).symm
  have h5 : AlgebraicIndependent K (fun u : {z : Index q G N // Observed S N z ∧ pivot t N α H z.val.1} =>
      II181.valAt N Ω α F H u.val) := by
    rw [h4]
    exact h3
  exact h5

end Main

section Test

omit hp in
/-- The variant applies to data that the Main Theorem excludes: with `D = 0` the hypotheses hold at a fixed second
parameter, and the hypotheses of the Main Theorem fail. -/
theorem zero_parameter_weight {C : Type} [Field C] {t : Data l q I G} (h : tests C t) (i₀ : I) :
    Bridge.testsAt (fun _ => False) C (zeroD t) ∧ ¬ tests C (zeroD t) := by
  refine ⟨⟨fun i => ⟨left_ne_zero_of_mul (h.1 i), fun a => a.elim⟩, h.2.1, h.2.2.1,
    fun i => ⟨fun a => a.elim, (h.2.2.2 i).2⟩⟩, fun h1 => h1.1 i₀ ?_⟩
  have h2 : red C ((zeroD t).D i₀) = 0 := by simp [zeroD, red]
  rw [h2, mul_zero]

end Test
end CandidateII.Joint.Fixed
