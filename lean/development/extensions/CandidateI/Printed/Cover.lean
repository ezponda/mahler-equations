import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.PrincipalNotation
import CandidateI.Thin.TraceTest
import CandidateI.Thin.TraceFace

/-!
# Theorem 6.3 (`paircones`): the sentences after the theorem

Article I, Section 6 (`transfer.tex`): the two special cases of the strict cover
test, and the full two-prime face.

* `limSupport_ray`: a ray `s = u g^j` has one limiting direction, `(ν_p(g) log p / log g)_p`.
* `limSupport_iUnion`: limits along a finite union of sets of dilations.
* `strictCover`: Theorem 6.3, values and ideal, in the form of `CandidateI.Principal.theorem_6_3`.
* `two_shares`: the test for `b_i = β_i e_{p_i}` with `β_1 + β_2 > 1`.
* `rays_anchors`, `rays`: a finite union of rays qualifies, with anchors of cost zero, and
  specialization on rays.
* `edge_mem`, `region_edge`, `noface`: a full two-prime face has no strict cover, since each region
  meets the edge in an interval of length at most `1 - ‖b_i‖₁` in one coordinate.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial Filter Topology
open I4Base.Operators (action)
open CandidateI.PrincipalNotation
open CandidateI.Thin CandidateI.Thin.TraceTest
open CandidateI.Thin.Final (listSupport limitingSupport idealForms limitingSupport_eq)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet} {L : Labels} {I : Type}

/-- `log s(a) = ∑_p a_p log p`. -/
theorem log_index (hS : PrimeSet S) (a : S →₀ ℕ) : Real.log (index S a : ℝ) = Lg a := by
  rw [← Final.dil_eq_index, log_dil hS]

/-! ### Limits along rays and along finite unions -/

theorem ray_identity (x y l a b j : ℝ) (ha : a ≠ 0) (hb : b + j * a ≠ 0) :
    y * l / a + (x * a - y * b) * l / a / (b + j * a) = (x + j * y) * l / (b + j * a) := by
  rw [div_div, div_add_div _ _ ha (mul_ne_zero ha hb), div_eq_div_iff (mul_ne_zero ha (mul_ne_zero ha hb)) hb]
  ring

theorem single_nonneg_apply (q : S) {β : ℝ} (h : 0 ≤ β) (p : S) : 0 ≤ (Pi.single q β : S → ℝ) p := by
  by_cases e : p = q
  · rw [e, Pi.single_eq_same]
    exact h
  · rw [Pi.single_eq_of_ne e]

/-- The only limit of `x(s)` along the ray `s = u g^j` is `x(g) = (ν_p(g) log p / log g)_p`. -/
theorem limSupport_ray {u g : ℕ} (hu : 1 ≤ u) (hg : 2 ≤ g) :
    Fam.limSupport S {s | ∃ j : ℕ, s = u * g ^ j} ⊆ {Fam.xvec S g} := by
  intro y hy
  have lg : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  let c : S → ℝ := fun ℓ => ((u.factorization ℓ : ℝ) * Real.log g -
    (g.factorization ℓ : ℝ) * Real.log u) * Real.log ((ℓ : ℕ) : ℝ) / Real.log g
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (Fam.xvec S) (atTop ⊓ 𝓟 {s | ∃ j : ℕ, s = u * g ^ j}) (𝓝 (Fam.xvec S g)) := by
    refine tendsto_pi_nhds.mpr fun ℓ => ?_
    have base : Tendsto (fun s : ℕ => Fam.xvec S g ℓ + c ℓ / Real.log (s : ℝ)) atTop
        (𝓝 (Fam.xvec S g ℓ + 0)) :=
      tendsto_const_nhds.add (hlog.const_div_atTop (c ℓ))
    rw [add_zero] at base
    refine (base.mono_left inf_le_left).congr' ?_
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with s ls hs
    obtain ⟨j, rfl⟩ := hs
    have un : u ≠ 0 := by omega
    have gn : g ≠ 0 := by omega
    have ev : Real.log ((u * g ^ j : ℕ) : ℝ) = Real.log u + j * Real.log g := by
      push_cast
      rw [Real.log_mul (by exact_mod_cast un) (pow_ne_zero _ (by exact_mod_cast gn)), Real.log_pow]
    have fac : ((u * g ^ j).factorization ℓ : ℝ) = u.factorization ℓ + j * g.factorization ℓ := by
      rw [Nat.factorization_mul un (pow_ne_zero _ gn), Nat.factorization_pow]
      simp
    simp only [Fam.xvec, c]
    rw [ev] at ls ⊢
    rw [fac]
    exact ray_identity _ _ _ _ _ _ lg.ne' ls.ne'
  have le : map (Fam.xvec S) (atTop ⊓ 𝓟 {s | ∃ j : ℕ, s = u * g ^ j}) ≤ 𝓝 (Fam.xvec S g) := lim
  have cluster : ClusterPt y (𝓝 (Fam.xvec S g)) := ClusterPt.mono hy le
  exact eq_of_nhds_neBot cluster

/-- A limit along a finite union of sets of dilations is a limit along one of them. -/
theorem limSupport_iUnion {ι : Type*} [Finite ι] (T : ι → Set ℕ) :
    Fam.limSupport S (⋃ i, T i) ⊆ ⋃ i, Fam.limSupport S (T i) := by
  intro y hy
  by_contra out
  have h : ∀ i, ∃ U ∈ 𝓝 y, ∀ᶠ s in atTop, s ∈ T i → Fam.xvec S s ∉ U := by
    intro i
    have hi : ¬ MapClusterPt y (atTop ⊓ 𝓟 (T i)) (Fam.xvec S) := fun h =>
      out (Set.mem_iUnion.mpr ⟨i, h⟩)
    rw [mapClusterPt_iff_frequently] at hi
    push Not at hi
    obtain ⟨U, hU, hn⟩ := hi
    exact ⟨U, hU, Filter.eventually_inf_principal.mp hn⟩
  choose U hU hn using h
  have freq := mapClusterPt_iff_frequently.mp hy (⋂ i, U i) (Filter.iInter_mem.mpr hU)
  have none : ∀ᶠ s in atTop ⊓ 𝓟 (⋃ i, T i), Fam.xvec S s ∉ ⋂ i, U i := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Filter.eventually_all.mpr hn] with s hs mem all
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
    exact hs i hi (Set.mem_iInter.mp all i)
  exact freq (none.mono fun _ h => h)

theorem smooth_listSupport (hS : PrimeSet S) (B : I → L → RowRing S) :
    Fam.Smooth S (listSupport B) := by
  rintro s ⟨i, j, a, -, rfl⟩
  refine ⟨(indexPos hS a).ne', fun ℓ hℓ => ?_⟩
  exact FacePrinted.prime_dvd_index hS (Nat.prime_of_mem_primeFactors hℓ)
    (Nat.dvd_of_mem_primeFactors hℓ)

/-- The limiting directions lie in the unit simplex. -/
theorem limiting_simplex (hS : PrimeSet S) (B : I → L → RowRing S) {x : S → ℝ}
    (hx : x ∈ limitingSupport B) : (∀ p, 0 ≤ x p) ∧ ∑ p, x p = 1 := by
  rw [limitingSupport_eq] at hx
  exact Fam.limSupport_sub S (fun ℓ h => hS ℓ h) (smooth_listSupport hS B) hx

/-! ### The strict cover test: two special cases -/

/-- Theorem 6.3, values and ideal, as in `CandidateI.Principal.theorem_6_3`. Uses: input (a). -/
theorem strictCover [ExternalInput.Evertse] [Fintype I] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] (b : ι → S → ℝ) (hb : ∀ i p, 0 ≤ b i p) (hb₁ : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cover : ∀ x ∈ limitingSupport B, ∃ i, ∀ p, b i p ≤ x p)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) :=
  complexForm hS B reg lt (PairconesPrinted.paircones_printed (f := fun i => action hS (B i)) hS
    ⟨nz, lt⟩ B reg (fun _ => rfl) (fun l h e => conductors h (e ▸ l.property)) hb hb₁ strict
    fun x h => cover x ((limit_mem B x).mp h))

/-- **After Theorem 6.3**: "For `b_i = β_i e_{p_i}` the test allows a choice between two prime shares
with `β_1 + β_2 > 1`." If every limiting direction has a share of `p₁` at least `β₁` or a share of
`p₂` at least `β₂`, the conclusions of Theorem 6.3 hold.
Uses: input (a). -/
theorem two_shares [ExternalInput.Evertse] [Fintype I] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    (p₁ p₂ : S) (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁ ∧ β₁ ≤ 1) (h₂ : 0 ≤ β₂ ∧ β₂ ≤ 1) (sum : 1 < β₁ + β₂)
    (choice : ∀ x ∈ limitingSupport B, β₁ ≤ x p₁ ∨ β₂ ≤ x p₂)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  let b : Bool → S → ℝ := fun i => if i then Pi.single p₁ β₁ else Pi.single p₂ β₂
  have s₁ : ∑ p, b true p = β₁ := by simp [b]
  have s₂ : ∑ p, b false p = β₂ := by simp [b]
  have single (q : S) {β : ℝ} (h : 0 ≤ β) (x : S → ℝ) (hx : ∀ p, 0 ≤ x p) (le : β ≤ x q) (p : S) :
      (Pi.single q β : S → ℝ) p ≤ x p := by
    by_cases e : p = q
    · subst e
      simpa using le
    · rw [Pi.single_eq_of_ne e]
      exact hx p
  refine strictCover hS B reg conductors b ?_ ?_ ?_ ?_ α nz lt
  · rintro (_ | _) p
    · exact single_nonneg_apply _ h₂.1 p
    · exact single_nonneg_apply _ h₁.1 p
  · rintro (_ | _)
    · exact s₂.trans_le h₂.2
    · exact s₁.trans_le h₁.2
  · rw [Fintype.sum_bool, s₁, s₂]
    linarith
  · intro x hx
    have pos := (limiting_simplex hS B hx).1
    rcases choice x hx with h | h
    · exact ⟨true, single p₁ h₁.1 x pos h⟩
    · exact ⟨false, single p₂ h₂.1 x pos h⟩

/-- **After Theorem 6.3**: "A finite union of rays `s = u g^j`, with fixed integers `u ≥ 1` and
`g ≥ 2`, also qualifies. Each ray has just one limiting direction, `(ν_p(g) log p / log g)_p`, which
can itself serve as an anchor of cost zero." If the support lies in finitely many rays, every
limiting direction is one of the vectors `x(g_i)`, and those that occur have `‖x(g_i)‖₁ = 1`. -/
theorem rays_anchors (hS : PrimeSet S) (B : I → L → RowRing S) {ι : Type} [Finite ι]
    (u g : ι → ℕ) (hu : ∀ i, 1 ≤ u i) (hg : ∀ i, 2 ≤ g i)
    (support : ∀ s ∈ listSupport B, ∃ (i : ι) (j : ℕ), s = u i * g i ^ j) :
    ∀ x ∈ limitingSupport B, ∃ i,
      (x = fun p : S => ((g i).factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) / Real.log (g i)) ∧
      (∀ p, 0 ≤ x p) ∧ ∑ p, x p = 1 := by
  intro x hx
  have simplex := limiting_simplex hS B hx
  rw [limitingSupport_eq] at hx
  have sub : listSupport B ⊆ ⋃ i, {s | ∃ j : ℕ, s = u i * g i ^ j} := fun s hs =>
    Set.mem_iUnion.mpr (support s hs)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (limSupport_iUnion _ (Scope.limSupport_mono sub hx))
  exact ⟨i, limSupport_ray (hu i) (hg i) hi, simplex⟩

/-- **After Theorem 6.3**: "Thus specialization on rays follows internally." If every supported
dilation lies on one of finitely many rays `u_i g_i^j`, `u_i ≥ 1`, `g_i ≥ 2`, the values at every
algebraic `0 < |α| < 1` in the given complex embedding have the class rank as transcendence degree,
and the affine forms generate the ideal of relations.
Uses: input (a), as Theorem 6.3. Theorem 2.8 with condition (iii) gives the same without it. -/
theorem rays [ExternalInput.Evertse] [Fintype I] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] (u g : ι → ℕ) (hu : ∀ i, 1 ≤ u i) (hg : ∀ i, 2 ≤ g i)
    (support : ∀ s ∈ listSupport B, ∃ (i : ι) (j : ℕ), s = u i * g i ^ j)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  have anchors := rays_anchors hS B u g hu hg support
  let x : ι → S → ℝ := fun i p =>
    ((g i).factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) / Real.log (g i)
  refine strictCover hS B reg conductors
    (ι := {i : ι // (∀ p, 0 ≤ x i p) ∧ ∑ p, x i p = 1}) (fun i => x i.val)
    (fun i => i.property.1) (fun i => i.property.2.le) ?_ ?_ α nz lt
  · rw [Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr i.property.2.symm]
    exact one_pos
  · intro y hy
    obtain ⟨i, rfl, pos, one⟩ := anchors y hy
    exact ⟨⟨i, pos, one⟩, fun p => le_rfl⟩

/-! ### The full two-prime face -/

/-- The point of the edge of `p` and `q` with coordinate `t` at `p`. -/
def edge (p q : S) (t : ℝ) : S → ℝ := fun ℓ => if ℓ = p then t else if ℓ = q then 1 - t else 0

/-- **After Theorem 6.3**: "intersecting each region with that edge gives an interval of length at
most `1 - ‖b_i‖₁` in a single coordinate". -/
theorem region_edge {p q : S} (ne : p ≠ q) {b : S → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ) (hb₁ : ∑ ℓ, b ℓ ≤ 1) :
    ∃ u w : ℝ, w - u ≤ 1 - ∑ ℓ, b ℓ ∧
      {t | ∀ ℓ, b ℓ ≤ edge p q t ℓ} ⊆ Set.Icc u w := by
  by_cases h : ∃ t, ∀ ℓ, b ℓ ≤ edge p q t ℓ
  · obtain ⟨t₀, h₀⟩ := h
    have zero : ∀ ℓ, ℓ ≠ p ∧ ℓ ≠ q → b ℓ = 0 := by
      rintro ℓ ⟨h1, h2⟩
      have := h₀ ℓ
      rw [edge, ite_eq_right h1, ite_eq_right h2] at this
      exact le_antisymm this (hb ℓ)
    refine ⟨b p, 1 - b q, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · rw [Fintype.sum_eq_add p q ne zero]
      linarith
    · simpa [edge] using ht p
    · have := ht q
      rw [edge, ite_eq_right ne.symm, ite_eq_left rfl] at this
      linarith
  · refine ⟨0, 0, by linarith, fun t ht => absurd ⟨t, ht⟩ h⟩

/-- If all dilations `p^m q^n` are supported, the whole edge of `p` and `q` consists of limiting
directions. -/
theorem edge_mem (hS : PrimeSet S) (B : I → L → RowRing S) {p q : S} (ne : p ≠ q)
    (full : ∀ m n : ℕ, (p : ℕ) ^ m * (q : ℕ) ^ n ∈ listSupport B) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : edge p q t ∈ limitingSupport B := by
  have lp : 0 < Real.log ((p : ℕ) : ℝ) := Fam.prime_pos (fun ℓ h => hS ℓ h) p
  have lq : 0 < Real.log ((q : ℕ) : ℝ) := Fam.prime_pos (fun ℓ h => hS ℓ h) q
  let m : ℕ → ℕ := fun n => ⌊t / Real.log ((p : ℕ) : ℝ) * n⌋₊
  let r : ℕ → ℕ := fun n => ⌊(1 - t) / Real.log ((q : ℕ) : ℝ) * n⌋₊
  let s : ℕ → ℕ := fun n => (p : ℕ) ^ m n * (q : ℕ) ^ r n
  have floor {a : ℝ} (ha : 0 ≤ a) :
      Tendsto (fun n : ℕ => (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have mlim : Tendsto (fun n : ℕ => (m n : ℝ) / n * Real.log ((p : ℕ) : ℝ)) atTop (𝓝 t) := by
    have := (floor (div_nonneg h0 lp.le)).mul_const (Real.log ((p : ℕ) : ℝ))
    rwa [div_mul_cancel₀ _ lp.ne'] at this
  have rlim : Tendsto (fun n : ℕ => (r n : ℝ) / n * Real.log ((q : ℕ) : ℝ)) atTop (𝓝 (1 - t)) := by
    have := (floor (div_nonneg (by linarith : 0 ≤ 1 - t) lq.le)).mul_const
      (Real.log ((q : ℕ) : ℝ))
    rwa [div_mul_cancel₀ _ lq.ne'] at this
  have pn : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hS p p.property).ne_zero
  have qn : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hS q q.property).ne_zero
  have logs (n : ℕ) : Real.log (s n : ℝ) =
      m n * Real.log ((p : ℕ) : ℝ) + r n * Real.log ((q : ℕ) : ℝ) := by
    simp only [s]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ pn) (pow_ne_zero _ qn), Real.log_pow, Real.log_pow]
  have llim : Tendsto (fun n : ℕ => Real.log (s n : ℝ) / n) atTop (𝓝 1) := by
    have := mlim.add rlim
    rw [add_sub_cancel] at this
    refine this.congr fun n => ?_
    rw [logs]
    ring
  have large : Tendsto s atTop atTop := by
    have h : Tendsto (fun n : ℕ => Real.log (s n : ℝ)) atTop atTop := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos one_pos llim
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have h' : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop := by
      refine (Real.tendsto_exp_atTop.comp h).congr fun n => ?_
      refine Real.exp_log ?_
      simp only [s]
      have := (hS p p.property).pos
      have := (hS q q.property).pos
      positivity
    exact tendsto_natCast_atTop_iff.mp h'
  have fac (n : ℕ) (ℓ : S) : (s n).factorization ℓ =
      if ℓ = p then m n else if ℓ = q then r n else 0 := by
    have pq : ((p : ℕ) = ℓ) ↔ ℓ = p := by rw [eq_comm, Subtype.coe_inj]
    have qq : ((q : ℕ) = ℓ) ↔ ℓ = q := by rw [eq_comm, Subtype.coe_inj]
    simp only [s]
    rw [Nat.factorization_mul (pow_ne_zero _ (hS p p.property).ne_zero)
      (pow_ne_zero _ (hS q q.property).ne_zero), (hS p p.property).factorization_pow,
      (hS q q.property).factorization_pow, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [pq, qq]
    by_cases e : ℓ = p
    · have : ¬ ℓ = q := fun h => ne (e.symm.trans h)
      simp [e, ne]
    · simp [e]
  have lim : Tendsto (Fam.xvec S ∘ s) atTop (𝓝 (edge p q t)) := by
    refine tendsto_pi_nhds.mpr fun ℓ => ?_
    have ratio {c : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun n : ℕ => c n / n) atTop (𝓝 a)) :
        Tendsto (fun n : ℕ => c n / Real.log (s n : ℝ)) atTop (𝓝 a) := by
      have := h.div llim one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Pi.div_apply]
      exact div_div_div_cancel_right₀ this _ _
    by_cases e : ℓ = p
    · have value : edge p q t ℓ = t := by simp [edge, e]
      rw [value]
      refine (ratio (c := fun n => m n * Real.log ((p : ℕ) : ℝ))
        (mlim.congr fun n => by ring)).congr fun n => ?_
      simp only [Function.comp_apply, Fam.xvec, fac, ite_eq_left e]
      rw [e]
    · by_cases e' : ℓ = q
      · have value : edge p q t ℓ = 1 - t := by simp [edge, e', ne.symm]
        rw [value]
        refine (ratio (c := fun n => r n * Real.log ((q : ℕ) : ℝ))
          (rlim.congr fun n => by ring)).congr fun n => ?_
        simp only [Function.comp_apply, Fam.xvec, fac, ite_eq_right e, ite_eq_left e']
        rw [e']
      · have value : edge p q t ℓ = 0 := by simp [edge, e, e']
        rw [value]
        refine tendsto_const_nhds.congr fun n => ?_
        simp only [Function.comp_apply, Fam.xvec, fac, ite_eq_right e, ite_eq_right e', Nat.cast_zero, zero_mul,
          zero_div]
  rw [limitingSupport_eq]
  have into : Tendsto s atTop (atTop ⊓ 𝓟 (listSupport B)) :=
    tendsto_inf.mpr ⟨large, tendsto_principal.mpr (Eventually.of_forall fun n => full _ _)⟩
  exact MapClusterPt.of_comp into lim.mapClusterPt

/-- **After Theorem 6.3**: "A full two-prime face has no strict cover." If the support contains all
dilations `p^m q^n`, no finite family of regions `x ≥ b_i`, `b_i ≥ 0`, `‖b_i‖₁ ≤ 1`, with
`∑_i (1 - ‖b_i‖₁) < 1` contains every limiting direction. -/
theorem noface (hS : PrimeSet S) (B : I → L → RowRing S) {p q : S} (ne : p ≠ q)
    (full : ∀ m n : ℕ, (p : ℕ) ^ m * (q : ℕ) ^ n ∈ listSupport B) {ι : Type} [Fintype ι]
    (b : ι → S → ℝ) (hb : ∀ i ℓ, 0 ≤ b i ℓ) (hb₁ : ∀ i, ∑ ℓ, b i ℓ ≤ 1)
    (strict : ∑ i, (1 - ∑ ℓ, b i ℓ) < 1) :
    ¬ ∀ x ∈ limitingSupport B, ∃ i, ∀ ℓ, b i ℓ ≤ x ℓ := by
  intro cover
  choose u w short inside using fun i => region_edge ne (hb i) (hb₁ i)
  have sub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, Set.Icc (u i) (w i) := by
    intro t ht
    obtain ⟨i, hi⟩ := cover _ (edge_mem hS B ne full ht.1 ht.2)
    exact Set.mem_iUnion.mpr ⟨i, inside i hi⟩
  have vol := (MeasureTheory.measure_mono sub).trans
    (MeasureTheory.measure_iUnion_fintype_le (μ := MeasureTheory.volume) fun i => Set.Icc (u i) (w i))
  simp only [Real.volume_Icc, sub_zero] at vol
  have le : ∑ i, ENNReal.ofReal (w i - u i) ≤ ENNReal.ofReal (∑ i, (1 - ∑ ℓ, b i ℓ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (hb₁ i)]
    exact Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (short i)
  have := vol.trans le
  rw [ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hb₁ i))] at this
  exact absurd this (not_le.mpr strict)

end CandidateI.Printed
