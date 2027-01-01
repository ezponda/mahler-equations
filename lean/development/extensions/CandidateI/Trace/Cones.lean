import CandidateI.Thin.ConsIdent
import CandidateI.Thin.TraceTest

/-!
# Limiting supports of finitely generated sets of dilations (Article I, Section 9)

For integers `b_1, …, b_m ≥ 2` the limit points of `x(s)` along `s = f ∏ b_i^{k_i}`, `k_i ∈ ℕ`, with
`f` in a finite set of positive integers lie in the convex hull of the `x(b_i)`
(`limSupport_sub_cone`), and every point of the hull is a limit point when all these products occur
for one fixed `f` (`cone_sub_limSupport`). The second half is the density used in Remark 9.4
(`thinscope`) (4), (5), (6) and in the paragraph "Three bases".

`geo e` is `1/(1 − ∑_k X^{e_k})` expanded at the origin. Its coefficients are natural numbers and its
support is `{∑_k n_k e_k}` (`geo_support`); sums and products of such series have the union and the
sumset of the supports (`NatCoeffs`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset Filter Topology CandidateI.Thin
open CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.Cones
noncomputable section

variable {S : Alphabet}

/-! ### Limit points along products of fixed bases -/

/-- Limit points of `x(s)` along `s = f ∏ b_i^{k_i}`, `f ∈ F`, lie in the hull of the `x(b_i)`. -/
theorem limSupport_sub_cone (hs : PrimeSet S) {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i)
    {T : Set ℕ} {F : Finset ℕ} (hF : ∀ f ∈ F, f ≠ 0)
    (hT : ∀ t ∈ T, ∃ f ∈ F, ∃ k : Fin m → ℕ, t = (∏ i, b i ^ k i) * f) :
    Fam.limSupport S T ⊆ convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) := by
  refine (Fam.limSupport_sub_mul S hs (T := Set.range fun k : Fin m → ℕ => ∏ i, b i ^ k i)
    hF ?_).trans (Cons.limSupport_sub_hull b hb (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩))
  rintro t ht
  obtain ⟨f, hf, k, rfl⟩ := hT t ht
  exact ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩

/-- Every point of the hull of the `x(b_i)` is a limit point of `x(s)` along `s = f₀ ∏ b_i^{k_i}`:
take `k_i = ⌊n w_i / log b_i⌋` for the weights `w_i` of the point. -/
theorem cone_sub_limSupport {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {f₀ : ℕ} (hf₀ : f₀ ≠ 0)
    {T : Set ℕ} (hT : ∀ k : Fin m → ℕ, (∏ i, b i ^ k i) * f₀ ∈ T) :
    convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) ⊆ Fam.limSupport S T := by
  intro y hy
  obtain ⟨w, hw0, hw1, rfl⟩ := Cons.hull_sub _ hy
  have hb0 : ∀ i, b i ≠ 0 := fun i => by have := hb i; omega
  have hlogb : ∀ i, 0 < Real.log (b i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < b i by have := hb i; omega))
  let k : ℕ → Fin m → ℕ := fun n i => ⌊w i / Real.log (b i) * (n : ℝ)⌋₊
  let s : ℕ → ℕ := fun n => (∏ i, b i ^ k n i) * f₀
  have hk : ∀ i, Tendsto (fun n : ℕ => (k n i : ℝ) / n) atTop (𝓝 (w i / Real.log (b i))) :=
    fun i => (tendsto_nat_floor_mul_div_atTop (div_nonneg (hw0 i) (hlogb i).le)).comp
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have prod0 : ∀ n, (∏ i, b i ^ k n i) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have elog : ∀ n, Real.log (s n : ℝ) =
      (∑ i, (k n i : ℝ) * Real.log (b i : ℝ)) + Real.log (f₀ : ℝ) := by
    intro n
    simp only [s]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast prod0 n) (by exact_mod_cast hf₀),
      Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast pow_ne_zero (k n i) (hb0 i))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hlog : Tendsto (fun n : ℕ => Real.log (s n : ℝ) / n) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (∑ i, (k n i : ℝ) / n * Real.log (b i : ℝ)) +
        Real.log (f₀ : ℝ) * (1 / n)) atTop
        (𝓝 ((∑ i, w i / Real.log (b i : ℝ) * Real.log (b i : ℝ)) + Real.log (f₀ : ℝ) * 0)) :=
      (tendsto_finsetSum _ fun i _ => (hk i).mul_const _).add (hinv.const_mul _)
    have e1 : (∑ i, w i / Real.log (b i : ℝ) * Real.log (b i : ℝ)) + Real.log (f₀ : ℝ) * 0 = 1 := by
      rw [mul_zero, add_zero, ← hw1]
      exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (hlogb i).ne'
    rw [e1] at h
    refine h.congr fun n => ?_
    rw [elog, add_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have efac : ∀ n (ℓ : S), ((s n).factorization (ℓ : ℕ) : ℝ) =
      (∑ i, (k n i : ℝ) * ((b i).factorization (ℓ : ℕ) : ℝ)) + (f₀.factorization (ℓ : ℕ) : ℝ) := by
    intro n ℓ
    simp only [s]
    rw [Nat.factorization_mul (prod0 n) hf₀, Finsupp.add_apply, Nat.cast_add,
      Nat.factorization_prod (fun i _ => pow_ne_zero _ (hb0 i)), Finsupp.coe_finsetSum,
      Finset.sum_apply, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
  have hx : Tendsto (fun n => Fam.xvec S (s n)) atTop (𝓝 (∑ i, w i • Fam.xvec S (b i))) := by
    refine tendsto_pi_nhds.mpr fun ℓ => ?_
    have num : Tendsto (fun n : ℕ => ((s n).factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) / n)
        atTop (𝓝 ((∑ i, w i • Fam.xvec S (b i)) ℓ)) := by
      have h : Tendsto (fun n : ℕ => (∑ i, (k n i : ℝ) / n *
          (((b i).factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ))) +
          (f₀.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) * (1 / n)) atTop
          (𝓝 ((∑ i, w i / Real.log (b i : ℝ) *
            (((b i).factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ))) +
            (f₀.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) * 0)) :=
        (tendsto_finsetSum _ fun i _ => (hk i).mul_const _).add (hinv.const_mul _)
      have e1 : (∑ i, w i / Real.log (b i : ℝ) *
            (((b i).factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ))) +
            (f₀.factorization (ℓ : ℕ) : ℝ) * Real.log ((ℓ : ℕ) : ℝ) * 0 =
          (∑ i, w i • Fam.xvec S (b i)) ℓ := by
        rw [mul_zero, add_zero, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Fam.xvec]
        ring
      rw [e1] at h
      refine h.congr fun n => ?_
      rw [efac, add_mul, Finset.sum_mul, add_div, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    have h := num.div hlog one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Fam.xvec, Pi.div_apply]
    exact div_div_div_cancel_right₀ hn' _ _
  have hinf : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => Real.log (s n : ℝ)) atTop atTop := by
      refine (hlog.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
    exact tendsto_natCast_atTop_iff.mp
      (tendsto_atTop_mono (fun n => Real.log_le_self (Nat.cast_nonneg (s n))) h1)
  have mem : ∀ᶠ n in atTop, s n ∈ T := Eventually.of_forall fun n => hT (k n)
  have cl : MapClusterPt (∑ i, w i • Fam.xvec S (b i)) (atTop ⊓ 𝓟 T) (Fam.xvec S) :=
    MapClusterPt.of_comp (φ := s) (p := atTop)
      (tendsto_inf.mpr ⟨hinf, tendsto_principal.mpr mem⟩) hx.mapClusterPt
  exact cl

/-- **Limiting support of a translated cone of dilations.** -/
theorem limSupport_cone (hs : PrimeSet S) {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 2 ≤ b i) {f₀ : ℕ}
    (hf₀ : f₀ ≠ 0) :
    Fam.limSupport S {s | ∃ k : Fin m → ℕ, s = (∏ i, b i ^ k i) * f₀} =
      convexHull ℝ (Set.range fun i => Fam.xvec S (b i)) := by
  refine Set.Subset.antisymm (limSupport_sub_cone hs b hb (F := {f₀}) (by simpa using hf₀) ?_)
    (cone_sub_limSupport b hb hf₀ fun k => ⟨k, rfl⟩)
  rintro t ⟨k, rfl⟩
  exact ⟨f₀, Finset.mem_singleton_self _, k, rfl⟩

/-- Two bases: the limiting support of `{b^r b'^k}` is the segment from `x(b)` to `x(b')`. -/
theorem limSupport_two (hs : PrimeSet S) {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') :
    Fam.limSupport S {s | ∃ r k : ℕ, s = b ^ r * b' ^ k} =
      segment ℝ (Fam.xvec S b) (Fam.xvec S b') := by
  have two : ∀ i, 2 ≤ (![b, b'] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i
    · simpa using hb
    · simpa using hb'
  have h := limSupport_cone hs (![b, b'] : Fin 2 → ℕ) two one_ne_zero
  have e1 : {s : ℕ | ∃ k : Fin 2 → ℕ, s = (∏ i, (![b, b'] : Fin 2 → ℕ) i ^ k i) * 1} =
      {s | ∃ r k : ℕ, s = b ^ r * b' ^ k} := by
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k 0, k 1, by simp [Fin.prod_univ_two]⟩
    · rintro ⟨r, k, rfl⟩
      exact ⟨![r, k], by simp [Fin.prod_univ_two]⟩
  have e2 : (Set.range fun i => Fam.xvec S ((![b, b'] : Fin 2 → ℕ) i)) =
      {Fam.xvec S b, Fam.xvec S b'} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  rw [e1, e2, convexHull_pair] at h
  exact h

/-- Limit points along a finite union. -/
theorem limSupport_biUnion {ι : Type} (J : Finset ι) (T : ι → Set ℕ) :
    Fam.limSupport S (⋃ i ∈ J, T i) = ⋃ i ∈ J, Fam.limSupport S (T i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact Fam.limSupport_finite S Set.finite_empty
  | insert i J _ ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Fam.limSupport_union, ih]

/-! ### Series with coefficients in `ℕ` -/

/-- Every coefficient is a natural number. -/
def NatCoeffs (F : RowRing S) : Prop := ∀ a, ∃ n : ℕ, MvPowerSeries.coeff a F = n

theorem NatCoeffs.add {F G : RowRing S} (hF : NatCoeffs F) (hG : NatCoeffs G) :
    NatCoeffs (F + G) := fun a => by
  obtain ⟨m, hm⟩ := hF a
  obtain ⟨n, hn⟩ := hG a
  exact ⟨m + n, by rw [map_add, hm, hn, Nat.cast_add]⟩

theorem NatCoeffs.mul {F G : RowRing S} (hF : NatCoeffs F) (hG : NatCoeffs G) :
    NatCoeffs (F * G) := fun a => by
  choose f hf using hF
  choose g hg using hG
  exact ⟨∑ x ∈ antidiagonal a, f x.1 * g x.2, by
    rw [MvPowerSeries.coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [hf, hg]⟩

theorem NatCoeffs.sum {ι : Type} (J : Finset ι) {F : ι → RowRing S} (hF : ∀ i, NatCoeffs (F i)) :
    NatCoeffs (∑ i ∈ J, F i) := fun a => by
  choose f hf using hF
  exact ⟨∑ i ∈ J, f i a, by
    rw [map_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hf i a⟩

/-- No cancellation in products: the support of `F G` is the sum of the supports. -/
theorem coeff_mul_ne {F G : RowRing S} (hF : NatCoeffs F) (hG : NatCoeffs G) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (F * G) ≠ 0 ↔
      ∃ x y, x + y = a ∧ MvPowerSeries.coeff x F ≠ 0 ∧ MvPowerSeries.coeff y G ≠ 0 := by
  refine ⟨fun h => TraceTest.supp_mul h, ?_⟩
  rintro ⟨x, y, hxy, hx, hy⟩ h0
  choose f hf using hF
  choose g hg using hG
  have e : ((∑ z ∈ antidiagonal a, f z.1 * g z.2 : ℕ) : K) = 0 := by
    rw [← h0, MvPowerSeries.coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun z _ => by rw [hf, hg]
  have e' := (Finset.sum_eq_zero_iff.mp (Nat.cast_eq_zero.mp e)) (x, y)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr hxy)
  rcases mul_eq_zero.mp e' with h | h
  · exact hx (by rw [hf, show f x = 0 from h, Nat.cast_zero])
  · exact hy (by rw [hg, show g y = 0 from h, Nat.cast_zero])

/-- No cancellation in sums: the support of `∑ F_i` is the union of the supports. -/
theorem coeff_sum_ne {ι : Type} (J : Finset ι) {F : ι → RowRing S} (hF : ∀ i, NatCoeffs (F i))
    (a : S →₀ ℕ) : MvPowerSeries.coeff a (∑ i ∈ J, F i) ≠ 0 ↔
      ∃ i ∈ J, MvPowerSeries.coeff a (F i) ≠ 0 := by
  constructor
  · intro h
    rw [map_sum] at h
    exact Finset.exists_ne_zero_of_sum_ne_zero h
  · rintro ⟨i, hi, hne⟩ h0
    choose f hf using hF
    have e : ((∑ i ∈ J, f i a : ℕ) : K) = 0 := by
      rw [← h0, map_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (hf i a).symm
    exact hne (by rw [hf, (Finset.sum_eq_zero_iff.mp (Nat.cast_eq_zero.mp e)) i hi, Nat.cast_zero])

/-! ### The series `1/(1 − ∑ X^{e_k})` -/

variable {m : ℕ}

/-- `1/(1 − ∑_k X^{e_k})`, expanded at the origin. -/
def geo (e : Fin m → S →₀ ℕ) : RowRing S :=
  (1 - ∑ k, MvPowerSeries.monomial (e k) (1 : K))⁻¹

theorem constantCoeff_geo {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) :
    MvPowerSeries.constantCoeff (1 - ∑ k, MvPowerSeries.monomial (e k) (1 : K) : RowRing S) = 1 := by
  rw [map_sub, map_one, map_sum, Finset.sum_eq_zero, sub_zero]
  intro k _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial]
  exact ite_eq_right fun h => he k h.symm

theorem geo_mul {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) :
    geo e * (1 - ∑ k, MvPowerSeries.monomial (e k) (1 : K)) = 1 :=
  MvPowerSeries.inv_mul_cancel _ (by rw [constantCoeff_geo he]; exact one_ne_zero)

/-- The recurrence `[X^a] = δ_{a,0} + ∑_k [X^{a−e_k}]`. -/
theorem geo_coeff {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (geo e) = (if a = 0 then 1 else 0) +
      ∑ k, if e k ≤ a then MvPowerSeries.coeff (a - e k) (geo e) else 0 := by
  have h := geo_mul he
  rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_iff_eq_add] at h
  conv_lhs => rw [h]
  rw [map_add, MvPowerSeries.coeff_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPowerSeries.coeff_mul_monomial]
  split_ifs <;> simp

theorem geo_nat {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) : NatCoeffs (geo e) := by
  suffices H : ∀ n, ∀ a, TraceTest.size a = n → ∃ c : ℕ, MvPowerSeries.coeff a (geo e) = c from
    fun a => H _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha
  have key : ∀ k, ∃ c : ℕ, (if e k ≤ a then MvPowerSeries.coeff (a - e k) (geo e) else 0) = c := by
    intro k
    by_cases h : e k ≤ a
    · have hlt : TraceTest.size (a - e k) < n := by
        have h1 := TraceTest.size_add (a - e k) (e k)
        rw [tsub_add_cancel_of_le h, ha] at h1
        have := TraceTest.size_pos (he k)
        omega
      obtain ⟨c, hc⟩ := ih _ hlt (a - e k) rfl
      exact ⟨c, by rw [ite_eq_left h, hc]⟩
    · exact ⟨0, by rw [ite_eq_right h, Nat.cast_zero]⟩
  choose c hc using key
  refine ⟨(if a = 0 then 1 else 0) + ∑ k, c k, ?_⟩
  rw [geo_coeff he, Finset.sum_congr rfl fun k _ => hc k]
  push_cast
  rfl

/-- **The support of `1/(1 − ∑_k X^{e_k})`** is the set of the `∑_k n_k e_k`. -/
theorem geo_support (hs : PrimeSet S) {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (geo e) ≠ 0 ↔ ∃ n : Fin m → ℕ, a = ∑ k, n k • e k := by
  constructor
  · refine Cons.inv_support hs e he (fun _ => 1) (geo e) ?_ a
    simpa using geo_mul he
  · rintro ⟨n, rfl⟩
    suffices H : ∀ N, ∀ n : Fin m → ℕ, ∑ k, n k = N →
        MvPowerSeries.coeff (∑ k, n k • e k) (geo e) ≠ 0 from H _ n rfl
    choose q hq using geo_nat (S := S) he
    have recu : ∀ a, q a = (if a = 0 then 1 else 0) + ∑ k, if e k ≤ a then q (a - e k) else 0 := by
      intro a
      have h := geo_coeff he a
      simp only [hq] at h
      have h' : (q a : K) = (((if a = 0 then 1 else 0) +
          ∑ k, if e k ≤ a then q (a - e k) else 0 : ℕ) : K) := by
        rw [h]
        push_cast
        rfl
      exact Nat.cast_injective h'
    intro N
    induction N with
    | zero =>
      intro n hn
      have h0 : ∀ k, n k = 0 := fun k => (Finset.sum_eq_zero_iff.mp hn) k (mem_univ k)
      have e0 : ∑ k, n k • e k = 0 := Finset.sum_eq_zero fun k _ => by rw [h0 k, zero_smul]
      have h3 : 0 < q 0 := by
        rw [recu 0, ite_eq_left rfl]
        exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
      rw [e0, hq]
      exact_mod_cast h3.ne'
    | succ N ih =>
      intro n hn
      obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        rw [Finset.sum_eq_zero fun k _ => h k] at hn
        omega
      let n' : Fin m → ℕ := Function.update n j (n j - 1)
      have upd : ∀ k, n k = n' k + if k = j then 1 else 0 := by
        intro k
        by_cases h : k = j
        · subst h
          simp only [n', Function.update_self, ↓reduceIte]
          omega
        · simp [n', h]
      have hn' : ∑ k, n' k = N := by
        have : ∑ k, n k = ∑ k, n' k + 1 := by
          rw [Finset.sum_congr rfl fun k _ => upd k, Finset.sum_add_distrib]
          simp
        omega
      have split : ∑ k, n k • e k = ∑ k, n' k • e k + e j := by
        rw [Finset.sum_congr rfl fun k _ => by rw [upd k, add_smul], Finset.sum_add_distrib]
        simp [ite_smul]
      have pos : 0 < q (∑ k, n' k • e k) := by
        refine Nat.pos_of_ne_zero fun h => ih n' hn' ?_
        rw [hq, h, Nat.cast_zero]
      have h1 : q (∑ k, n' k • e k) ≤ ∑ k, if e k ≤ ∑ k, n' k • e k + e j then
          q (∑ k, n' k • e k + e j - e k) else 0 := by
        have h2 := Finset.single_le_sum (f := fun k => if e k ≤ ∑ k, n' k • e k + e j then
          q (∑ k, n' k • e k + e j - e k) else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right] at h2
        exact h2
      have h3 : 0 < q (∑ k, n k • e k) := by
        rw [recu, split]
        exact Nat.lt_of_lt_of_le pos (h1.trans (Nat.le_add_left _ _))
      rw [hq]
      exact_mod_cast h3.ne'

/-- The polynomial `1 − ∑_k X^{e_k}`. -/
theorem geo_regular {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) : RegularOperator S (geo e) := by
  refine ⟨1, Cons.stepsOp e fun _ => 1, Cons.constantCoeff_stepsOp he _, ?_⟩
  rw [Cons.coe_stepsOp, MvPolynomial.coe_one, mul_comm]
  simpa using geo_mul he

theorem regular_mul {F G : RowRing S} (hF : RegularOperator S F) (hG : RegularOperator S G) :
    RegularOperator S (F * G) := by
  obtain ⟨N, D, one, eq⟩ := hF
  obtain ⟨N', D', one', eq'⟩ := hG
  refine ⟨N * N', D * D', by rw [map_mul, one, one', mul_one], ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq, ← eq']
  ring

theorem regular_add {F G : RowRing S} (hF : RegularOperator S F) (hG : RegularOperator S G) :
    RegularOperator S (F + G) := by
  obtain ⟨N, D, one, eq⟩ := hF
  obtain ⟨N', D', one', eq'⟩ := hG
  refine ⟨D' * N + D * N', D * D', by rw [map_mul, one, one', mul_one], ?_⟩
  rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
    ← eq, ← eq']
  ring

theorem regular_sum {ι : Type} (J : Finset ι) {F : ι → RowRing S}
    (hF : ∀ i ∈ J, RegularOperator S (F i)) : RegularOperator S (∑ i ∈ J, F i) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, 1, map_one _, by simp⟩
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact regular_add (hF i (mem_insert_self _ _)) (ih fun k hk => hF k (mem_insert_of_mem hk))

/-! ### Vectors `x(s)` -/

/-- `x(ℓ) = e_ℓ` for `ℓ ∈ S`. -/
theorem xvec_prime (hs : PrimeSet S) (i : S) : Fam.xvec S (i : ℕ) = Pi.single i 1 := by
  funext ℓ
  have hl := Fam.prime_pos hs i
  unfold Fam.xvec
  rw [(hs i i.2).factorization]
  by_cases h : ℓ = i
  · subst h
    rw [Pi.single_eq_same, Finsupp.single_eq_same, Nat.cast_one, one_mul, div_self hl.ne']
  · rw [Pi.single_eq_of_ne h, Finsupp.single_eq_of_ne (fun e => h (Subtype.ext e)), Nat.cast_zero,
      zero_mul, zero_div]

/-- The dilation of `n e_i`. -/
theorem index_single (i : S) (n : ℕ) : index S (Finsupp.single i n) = (i : ℕ) ^ n := by
  unfold index
  rw [Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, pow_zero]
  · intro h
    exact absurd (mem_univ i) h

end
end CandidateI.Trace.Cones
