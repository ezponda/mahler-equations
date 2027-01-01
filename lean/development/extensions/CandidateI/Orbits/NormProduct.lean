import ArticleOne.I4DescensoPolyCost
import CandidateI.Orbits.LocalRoots
import Mathlib

/-!
# Integer polynomials from products of conjugates

The algebraic step in the proof of Corollary 13.3 of Article I. Let `z_{v,i} = k_{v,i} + ∑_j c_{v,i,j} X_j` be
finitely many affine forms with coefficients in `K`, grouped in lists `z_v`, and let `R` be a polynomial with
integer coefficients and degree at most `u` such that no `R(z_v)` vanishes. The product of all conjugates of the
polynomials `R(z_v)`, times a fixed integer, is a nonzero polynomial `P` with integer coefficients.

* `size_aeval`: the size of `R(z)` for a submultiplicative seminorm.
* `len`: the sum of the absolute values of the coefficients.
* `exists_product`: the degree of `P` is bounded, its coefficients are at most `(A ‖R‖)^D`, and at prescribed
  points `x_v` and embeddings `σ_v` one has `|P(x_v)| ≤ (A ‖R‖)^D |R(z_v(x_v))|`, with `A` and `D` independent
  of `R`.
-/

set_option autoImplicit false
open MvPolynomial Finset
open scoped Classical

namespace CandidateI.Orbits.NormProduct
noncomputable section
open ArticleI (K)

/-! ### Submultiplicative seminorms -/

section Size
variable {A : Type*} {I : Type} [CommRing A] (N : A → ℝ) (h0 : ∀ x, 0 ≤ N x) (hz : N 0 = 0)
  (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hmul : ∀ x y, N (x * y) ≤ N x * N y)
  (hint : ∀ n : ℤ, N (n : A) ≤ |(n : ℝ)|)

/-- `max(1, ‖R‖_∞)`. -/
def size (R : MvPolynomial I ℤ) : ℝ := max 1 (I4Descenso.sizeZ R : ℝ)

theorem one_le_size (R : MvPolynomial I ℤ) : 1 ≤ size R := le_max_left _ _

theorem coeff_le_size (R : MvPolynomial I ℤ) (a : I →₀ ℕ) : |((R.coeff a : ℤ) : ℝ)| ≤ size R := by
  by_cases h : R.coeff a = 0
  · rw [h, Int.cast_zero, abs_zero]
    exact zero_le_one.trans (one_le_size R)
  · have e : (R.coeff a).natAbs ≤ I4Descenso.sizeZ R :=
      Finset.le_sup (f := fun a => (R.coeff a).natAbs) (mem_support_iff.mpr h)
    have e' : |((R.coeff a : ℤ) : ℝ)| = ((R.coeff a).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [e']
    exact (by exact_mod_cast e : ((R.coeff a).natAbs : ℝ) ≤ I4Descenso.sizeZ R).trans (le_max_right _ _)

include hz hadd in
theorem seminorm_sum {ι : Type*} (s : Finset ι) (f : ι → A) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hz]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

include h0 hmul hint in
theorem seminorm_prod {ι : Type*} (s : Finset ι) (f : ι → A) : N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    simpa using hint 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hmul _ _).trans (mul_le_mul_of_nonneg_left ih (h0 _))

include h0 hmul hint in
theorem seminorm_pow (x : A) (n : ℕ) : N (x ^ n) ≤ N x ^ n := by
  have h := seminorm_prod N h0 hmul hint (Finset.range n) fun _ => x
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at h

/-- The number of monomials of degree at most `u`. -/
theorem card_support_le [Fintype I] {R : MvPolynomial I ℤ} {u : ℕ} (hR : R.totalDegree ≤ u) :
    R.support.card ≤ (u + 1) ^ Fintype.card I := by
  have h : R.support.card ≤ (Fintype.piFinset fun _ : I => Finset.range (u + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun a => (a : I → ℕ)) (fun a ha => ?_)
      (DFunLike.coe_injective.injOn)
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_)
    change a i < u + 1
    have d := (le_totalDegree ha).trans hR
    have e : a i ≤ a.sum fun _ e => e := by
      by_cases hi : i ∈ a.support
      · exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    omega
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range] at h

include h0 hz hadd hmul hint in
/-- The size of `R(z)`. -/
theorem size_aeval [Algebra ℤ A] [Fintype I] {R : MvPolynomial I ℤ} {u : ℕ} (hR : R.totalDegree ≤ u) (z : I → A) {Λ : ℝ}
    (one : 1 ≤ Λ) (hzΛ : ∀ i, N (z i) ≤ Λ) :
    N (aeval z R) ≤ (u + 1 : ℝ) ^ Fintype.card I * size R * Λ ^ u := by
  have Λ0 : 0 ≤ Λ := zero_le_one.trans one
  have term (a : I →₀ ℕ) (ha : a ∈ R.support) :
      N (algebraMap ℤ A (R.coeff a) * ∏ i, z i ^ a i) ≤ size R * Λ ^ u := by
    refine (hmul _ _).trans (mul_le_mul ?_ ?_ (h0 _) (zero_le_one.trans (one_le_size R)))
    · rw [eq_intCast (algebraMap ℤ A)]
      exact (hint _).trans (coeff_le_size R a)
    · refine (seminorm_prod N h0 hmul hint _ _).trans ?_
      calc ∏ i, N (z i ^ a i) ≤ ∏ i, Λ ^ a i :=
            Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ =>
              (seminorm_pow N h0 hmul hint _ _).trans (pow_le_pow_left₀ (h0 _) (hzΛ i) _)
        _ = Λ ^ a.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
        _ ≤ Λ ^ u := pow_le_pow_right₀ one ((le_totalDegree ha).trans hR)
  rw [aeval_def, eval₂_eq']
  refine (seminorm_sum N hz hadd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ term).trans ?_)
  rw [nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (zero_le_one.trans (one_le_size R)) (pow_nonneg Λ0 u))
  exact_mod_cast card_support_le hR

end Size

/-! ### The sum of the absolute values of the coefficients -/

section Len
variable {J : Type*}

def len (Q : MvPolynomial J ℂ) : ℝ := ∑ a ∈ Q.support, ‖Q.coeff a‖

theorem len_eq {Q : MvPolynomial J ℂ} {s : Finset (J →₀ ℕ)} (h : Q.support ⊆ s) :
    len Q = ∑ a ∈ s, ‖Q.coeff a‖ :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, norm_zero]

theorem len_nonneg (Q : MvPolynomial J ℂ) : 0 ≤ len Q := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem len_zero : len (0 : MvPolynomial J ℂ) = 0 := by rw [len, support_zero, Finset.sum_empty]

theorem coeff_le_len (Q : MvPolynomial J ℂ) (a : J →₀ ℕ) : ‖Q.coeff a‖ ≤ len Q := by
  by_cases h : a ∈ Q.support
  · exact Finset.single_le_sum (f := fun a => ‖Q.coeff a‖) (fun _ _ => norm_nonneg _) h
  · rw [notMem_support_iff.mp h, norm_zero]
    exact len_nonneg Q

theorem len_add (P Q : MvPolynomial J ℂ) : len (P + Q) ≤ len P + len Q := by
  rw [len_eq (support_add : (P + Q).support ⊆ P.support ∪ Q.support), len_eq Finset.subset_union_left,
    len_eq (Q := Q) (s := P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_add_le _ _

theorem len_monomial_mul (a : J →₀ ℕ) (c : ℂ) (Q : MvPolynomial J ℂ) :
    len (monomial a c * Q) ≤ ‖c‖ * len Q := by
  have sub : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    have h := mem_support_iff.mp hm
    rw [coeff_monomial_mul'] at h
    split_ifs at h with le
    · exact Finset.mem_image.mpr ⟨m - a, mem_support_iff.mpr fun z => h (by rw [z, mul_zero]),
        add_tsub_cancel_of_le le⟩
    · exact absurd rfl h
  rw [len_eq sub, Finset.sum_image fun _ _ _ _ h => add_left_cancel h, len, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => by rw [coeff_monomial_mul, norm_mul]

theorem len_mul (P Q : MvPolynomial J ℂ) : len (P * Q) ≤ len P * len Q := by
  have e : P * Q = ∑ a ∈ P.support, monomial a (P.coeff a) * Q := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.sum_mul]
  have f : len P * len Q = ∑ a ∈ P.support, ‖P.coeff a‖ * len Q := Finset.sum_mul _ _ _
  rw [e, f]
  exact (seminorm_sum len len_zero len_add _ _).trans (Finset.sum_le_sum fun a _ => len_monomial_mul a _ Q)

theorem len_C (c : ℂ) : len (C c : MvPolynomial J ℂ) ≤ ‖c‖ := by
  have sub : (C c : MvPolynomial J ℂ).support ⊆ {0} := support_monomial_subset
  rw [len_eq sub, Finset.sum_singleton, coeff_zero_C]

theorem len_int (n : ℤ) : len ((n : MvPolynomial J ℂ)) ≤ |(n : ℝ)| := by
  have e : (n : MvPolynomial J ℂ) = C (n : ℂ) := (map_intCast (C : ℂ →+* MvPolynomial J ℂ) n).symm
  rw [e]
  exact (len_C _).trans_eq (Complex.norm_intCast n)

end Len

/-! ### The product of the conjugates -/

section Product
variable {I J V : Type} (k : V → I → K) (c : V → I → J → K)

/-- The field generated by the coefficients. -/
def field : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ ((Set.range fun x : V × I => k x.1 x.2) ∪
    Set.range fun x : V × I × J => c x.1 x.2.1 x.2.2)

theorem k_mem (v : V) (i : I) : k v i ∈ field k c :=
  IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨(v, i), rfl⟩)

theorem c_mem (v : V) (i : I) (j : J) : c v i j ∈ field k c :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨(v, i, j), rfl⟩)

abbrev Conjugates := field k c →ₐ[ℚ] K

/-- Composition of an automorphism of `K` with the conjugates. -/
def compose (g : K ≃ₐ[ℚ] K) : Conjugates k c ≃ Conjugates k c where
  toFun τ := (g : K →ₐ[ℚ] K).comp τ
  invFun τ := (g.symm : K →ₐ[ℚ] K).comp τ
  left_inv τ := AlgHom.ext fun x => g.symm_apply_apply (τ x)
  right_inv τ := AlgHom.ext fun x => g.apply_symm_apply (τ x)

theorem map_int_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (f : A →+* B) (z : I → A)
    (R : MvPolynomial I ℤ) : f (aeval z R) = aeval (fun i => f (z i)) R := by
  have commutes (n : ℤ) : f (algebraMap ℤ A n) = algebraMap ℤ B n := by
    rw [eq_intCast (algebraMap ℤ A), eq_intCast (algebraMap ℤ B), map_intCast]
  exact comp_aeval_apply z ({ f with commutes' := commutes } : A →ₐ[ℤ] B) R

/-- The polynomials whose coefficients are algebraic integers. -/
def integers : Subring (MvPolynomial J K) where
  carrier := {Q | ∃ q : MvPolynomial J (integralClosure ℤ K),
    MvPolynomial.map (algebraMap (integralClosure ℤ K) K) q = Q}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, map_neg _ _⟩

theorem mem_integers {Q : MvPolynomial J K} : Q ∈ integers ↔ ∃ q : MvPolynomial J (integralClosure ℤ K),
    MvPolynomial.map (algebraMap (integralClosure ℤ K) K) q = Q := Iff.rfl

theorem C_mem_integers {x : K} (h : IsIntegral ℤ x) : (C x : MvPolynomial J K) ∈ integers :=
  mem_integers.mpr ⟨C ⟨x, h⟩, by rw [map_C]; rfl⟩

theorem X_mem_integers (j : J) : (X j : MvPolynomial J K) ∈ integers :=
  mem_integers.mpr ⟨X j, map_X _ _⟩

theorem integral_coeff {Q : MvPolynomial J K} (h : Q ∈ integers) (a : J →₀ ℕ) : IsIntegral ℤ (Q.coeff a) := by
  obtain ⟨q, rfl⟩ := mem_integers.mp h
  rw [coeff_map]
  exact (q.coeff a).2

instance galois : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A polynomial over `K` with integral coefficients fixed by all automorphisms has coefficients in `ℤ`. -/
theorem exists_descent {Q : MvPolynomial J K} (int : Q ∈ integers)
    (fix : ∀ g : K ≃ₐ[ℚ] K, MvPolynomial.map (g : K →+* K) Q = Q) :
    ∃ P : MvPolynomial J ℤ, MvPolynomial.map (Int.castRingHom K) P = Q := by
  have coef (a : J →₀ ℕ) : ∃ n : ℤ, (n : K) = Q.coeff a := by
    have h : Q.coeff a ∈ (⊥ : IntermediateField ℚ K) := (InfiniteGalois.mem_bot_iff_fixed _).mpr fun g => by
      conv_rhs => rw [← fix g]
      rw [coeff_map]
      rfl
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
    have hi := integral_coeff int a
    rw [← hq, isIntegral_algebraMap_iff] at hi
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    refine ⟨n, ?_⟩
    rw [← hq, ← hn]
    simp
  have range : Q ∈ Set.range (MvPolynomial.map (σ := J) (Int.castRingHom K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_coeffs_iff.mp hx
    exact coef a
  exact range

theorem substitution_integral [Fintype I] {R : MvPolynomial I ℤ} {u : ℕ} (hR : R.totalDegree ≤ u) {m : ℤ}
    {z : I → MvPolynomial J K} (h : ∀ i, (m : MvPolynomial J K) * z i ∈ integers) :
    (m : MvPolynomial J K) ^ u * aeval z R ∈ integers := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have le : a.degree ≤ u := (le_totalDegree ha).trans hR
  have e : (m : MvPolynomial J K) ^ u * (algebraMap ℤ (MvPolynomial J K) (R.coeff a) * ∏ i, z i ^ a i) =
      (R.coeff a : MvPolynomial J K) * (m : MvPolynomial J K) ^ (u - a.degree) *
        ∏ i, ((m : MvPolynomial J K) * z i) ^ a i := by
    simp only [mul_pow]
    have ic : algebraMap ℤ (MvPolynomial J K) (R.coeff a) = (R.coeff a : MvPolynomial J K) := eq_intCast _ _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ic]
    conv_lhs => rw [← Nat.sub_add_cancel le, pow_add]
    ring
  rw [e]
  exact Subring.mul_mem _ (Subring.mul_mem _ (intCast_mem _ _) (Subring.pow_mem _ (intCast_mem _ _) _))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (h i) _)

section Forms
variable [Fintype J]

/-- The affine forms over the field of the coefficients. -/
def form (v : V) (i : I) : MvPolynomial J (field k c) :=
  C ⟨k v i, k_mem k c v i⟩ + ∑ j, C ⟨c v i j, c_mem k c v i j⟩ * X j

theorem form_degree (v : V) (i : I) : (form k c v i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun j _ => ?_))
  · rw [totalDegree_C]
    exact zero_le_one
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]

theorem substitution_degree [Fintype I] {R : MvPolynomial I ℤ} {u : ℕ} (hR : R.totalDegree ≤ u) (v : V) :
    (aeval (form k c v) R).totalDegree ≤ u := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun a ha => (totalDegree_mul _ _).trans ?_
  have e : (algebraMap ℤ (MvPolynomial J (field k c)) (R.coeff a)).totalDegree = 0 := by
    have ic : algebraMap ℤ (MvPolynomial J (field k c)) (R.coeff a) = C ((R.coeff a : ℤ) : field k c) :=
      (eq_intCast _ _).trans (map_intCast (C : field k c →+* MvPolynomial J (field k c)) _).symm
    rw [ic, totalDegree_C]
  rw [e, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (form k c v i ^ a i).totalDegree ≤ ∑ i, a i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (form_degree k c v i))
    _ = a.degree := (Finsupp.degree_eq_sum a).symm
    _ ≤ u := (le_totalDegree ha).trans hR

variable [Fintype I] [Fintype V]

instance finite_field : FiniteDimensional ℚ (field k c) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

instance finite_conjugates : Fintype (Conjugates k c) := Fintype.ofFinite _

/-- The product of the conjugates of the `R(z_v)`, multiplied by `m^u` each. -/
def full (m : ℤ) (u : ℕ) (R : MvPolynomial I ℤ) : MvPolynomial J K :=
  ∏ p : Conjugates k c × V, (m : MvPolynomial J K) ^ u *
    MvPolynomial.map (p.1 : field k c →+* K) (aeval (form k c p.2) R)

theorem full_fixed (m : ℤ) (u : ℕ) (R : MvPolynomial I ℤ) (g : K ≃ₐ[ℚ] K) :
    MvPolynomial.map (g : K →+* K) (full k c m u R) = full k c m u R := by
  rw [full, map_prod]
  refine Fintype.prod_equiv ((compose k c g).prodCongr (Equiv.refl V)) _ _ fun p => ?_
  rw [map_mul, map_pow, map_intCast, MvPolynomial.map_map]
  rfl

theorem exists_multiplier : ∃ m : ℤ, m ≠ 0 ∧ ∀ (τ : Conjugates k c) (v : V) (i : I),
    (m : MvPolynomial J K) * MvPolynomial.map (τ : field k c →+* K) (form k c v i) ∈ integers := by
  have : Algebra.IsAlgebraic ℤ (field k c) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := field k c)).mpr inferInstance
  obtain ⟨m, hm, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (A := field k c)
    ((Finset.univ.image fun x : V × I => (⟨k x.1 x.2, k_mem k c x.1 x.2⟩ : field k c)) ∪
      Finset.univ.image fun x : V × I × J => ⟨c x.1 x.2.1 x.2.2, c_mem k c x.1 x.2.1 x.2.2⟩)
  refine ⟨m, hm, fun τ v i => ?_⟩
  have conj {x : field k c} (h : IsIntegral ℤ (m • x)) : (C (m * τ x) : MvPolynomial J K) ∈ integers := by
    refine C_mem_integers ?_
    have h' := h.map (τ.restrictScalars ℤ)
    rwa [map_zsmul, zsmul_eq_mul] at h'
  have expand : (m : MvPolynomial J K) * MvPolynomial.map (τ : field k c →+* K) (form k c v i) =
      C (m * τ ⟨k v i, k_mem k c v i⟩) + ∑ j, C (m * τ ⟨c v i j, c_mem k c v i j⟩) * X j := by
    rw [form, map_add, map_sum, map_C, mul_add, Finset.mul_sum, map_mul, map_intCast]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, map_C, map_X, map_mul, map_intCast, mul_assoc]
    rfl
  rw [expand]
  refine Subring.add_mem _ (conj (int _ ?_)) (Subring.sum_mem _ fun j _ =>
    Subring.mul_mem _ (conj (int _ ?_)) (X_mem_integers j))
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, i), Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, i, j), Finset.mem_univ _, rfl⟩)

/-- **The integer polynomial of the proof of Corollary 13.3.** The constants `D` and `A` depend on the affine
forms, the degree bound `u`, the embeddings `σ_v` and the points `x_v`, not on `R`. -/
theorem exists_product (u : ℕ) (σ : V → K →+* ℂ) (x : V → J → ℂ) :
    ∃ (D : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ R : MvPolynomial I ℤ, R.totalDegree ≤ u →
      (∀ v, aeval (fun i => σ v (k v i) + ∑ j, σ v (c v i j) * x v j) R ≠ (0 : ℂ)) →
      ∃ P : MvPolynomial J ℤ, P ≠ 0 ∧ P.totalDegree ≤ D ∧ (I4Descenso.sizeZ P : ℝ) ≤ (A * size R) ^ D ∧
        ∀ v, ‖aeval (x v) P‖ ≤
          (A * size R) ^ D * ‖aeval (fun i => σ v (k v i) + ∑ j, σ v (c v i j) * x v j) R‖ := by
  obtain ⟨m, hm, int⟩ := exists_multiplier k c
  let T := Conjugates k c × V
  -- the values of the conjugate forms
  let y (v : V) (p : T) (i : I) : ℂ :=
    eval₂ ((σ v).comp (p.1 : field k c →+* K)) (x v) (form k c p.2 i)
  let l (p : T) (i : I) : ℝ :=
    len (MvPolynomial.map ((ArticleI.embed).comp (p.1 : field k c →+* K)) (form k c p.2 i))
  let Λ : ℝ := 1 + ∑ p, ∑ i, l p i + ∑ v, ∑ p, ∑ i, ‖y v p i‖
  have l0 (p : T) (i : I) : 0 ≤ l p i := len_nonneg _
  have sl : 0 ≤ ∑ p, ∑ i, l p i := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun i _ => l0 p i
  have sy : 0 ≤ ∑ v, ∑ p, ∑ i, ‖y v p i‖ := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have one : 1 ≤ Λ := by unfold Λ; linarith
  have hl (p : T) (i : I) : l p i ≤ Λ := by
    have h1 : l p i ≤ ∑ i, l p i := Finset.single_le_sum (fun i _ => l0 p i) (Finset.mem_univ i)
    have h2 : ∑ i, l p i ≤ ∑ p, ∑ i, l p i := Finset.single_le_sum (f := fun p => ∑ i, l p i)
      (fun p _ => Finset.sum_nonneg fun i _ => l0 p i) (Finset.mem_univ p)
    unfold Λ
    linarith
  have hy (v : V) (p : T) (i : I) : ‖y v p i‖ ≤ Λ := by
    have h1 : ‖y v p i‖ ≤ ∑ i, ‖y v p i‖ :=
      Finset.single_le_sum (f := fun i => ‖y v p i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, ‖y v p i‖ ≤ ∑ p, ∑ i, ‖y v p i‖ := Finset.single_le_sum (f := fun p => ∑ i, ‖y v p i‖)
      (fun p _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ p)
    have h3 : ∑ p, ∑ i, ‖y v p i‖ ≤ ∑ v, ∑ p, ∑ i, ‖y v p i‖ :=
      Finset.single_le_sum (f := fun v => ∑ p, ∑ i, ‖y v p i‖)
        (fun v _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ v)
    unfold Λ
    linarith
  let A : ℝ := |(m : ℝ)| ^ u * ((u + 1 : ℝ) ^ Fintype.card I * Λ ^ u)
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have mu : (1 : ℝ) ≤ |(m : ℝ)| ^ u := one_le_pow₀ m1
  have rest : (1 : ℝ) ≤ (u + 1 : ℝ) ^ Fintype.card I * Λ ^ u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]))
      (one_le_pow₀ one)
  have A1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le mu rest
  let D := Fintype.card T * (u + 1)
  have cardD : Fintype.card T ≤ D := Nat.le_mul_of_pos_right _ u.succ_pos
  refine ⟨D, A, A1, fun R hR ne => ?_⟩
  have AS : 1 ≤ A * size R := one_le_mul_of_one_le_of_one_le A1 (one_le_size R)
  have factor : |(m : ℝ)| ^ u * ((u + 1 : ℝ) ^ Fintype.card I * size R * Λ ^ u) = A * size R := by
    unfold A
    ring
  have intFull : full k c m u R ∈ integers := Subring.prod_mem _ fun p _ => by
    rw [map_int_aeval]
    exact substitution_integral hR fun i => int p.1 p.2 i
  obtain ⟨P, hP⟩ := exists_descent intFull (full_fixed k c m u R)
  -- the values
  have valueForm (v : V) (p : T) :
      eval₂ ((σ v).comp (p.1 : field k c →+* K)) (x v) (aeval (form k c p.2) R) = aeval (y v p) R :=
    map_int_aeval (eval₂Hom ((σ v).comp (p.1 : field k c →+* K)) (x v)) _ R
  have value (v : V) : aeval (x v) P = ∏ p : T, (m : ℂ) ^ u * aeval (y v p) R := by
    have e : aeval (x v) P = eval₂ (σ v) (x v) (full k c m u R) := by
      rw [← hP, eval₂_map, aeval_def]
      exact congrArg (fun f => eval₂ f (x v) P) (Subsingleton.elim _ _)
    rw [e]
    change eval₂Hom (σ v) (x v) (full k c m u R) = _
    rw [full, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_mul, map_pow, map_intCast, coe_eval₂Hom, eval₂_map, valueForm]
  have own (v : V) : y v ((field k c).val, v) = fun i => σ v (k v i) + ∑ j, σ v (c v i j) * x v j := by
    funext i
    change eval₂ _ _ (form k c v i) = _
    rw [form, eval₂_add, eval₂_C, eval₂_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X]
    rfl
  have nonzero (v : V) : aeval (form k c v) R ≠ 0 := fun h => ne v (by
    rw [← own v, ← valueForm v ((field k c).val, v), h, eval₂_zero])
  have fullne : full k c m u R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by
    refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hm)) fun h => nonzero p.2 ?_
    exact MvPolynomial.map_injective _ (p.1 : field k c →+* K).injective (by rw [h, map_zero])
  refine ⟨P, fun h => fullne (by rw [← hP, h, map_zero]), ?_, ?_, fun v => ?_⟩
  · -- the degree
    have same : P.totalDegree = (full k c m u R).totalDegree := by
      rw [← hP, totalDegree, totalDegree,
        support_map_of_injective P (show Function.Injective (Int.castRingHom K) from Int.cast_injective)]
    rw [same]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _p : T, u := Finset.sum_le_sum fun p _ => by
          refine (totalDegree_mul _ _).trans ?_
          have z : ((m : MvPolynomial J K) ^ u).totalDegree = 0 := by
            rw [← map_intCast (C : K →+* MvPolynomial J K), ← map_pow, totalDegree_C]
          rw [z, zero_add]
          have sub := (support_map_subset (p.1 : field k c →+* K) (aeval (form k c p.2) R))
          exact (Finset.sup_mono sub).trans (substitution_degree k c hR p.2)
      _ = Fintype.card T * u := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ D := Nat.mul_le_mul_left _ u.le_succ
  · -- the coefficients
    have big : len (MvPolynomial.map ArticleI.embed (full k c m u R)) ≤ (A * size R) ^ Fintype.card T := by
      rw [full, map_prod]
      refine (seminorm_prod len len_nonneg len_mul len_int _ _).trans ?_
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun p _ => len_nonneg _) fun p _ => ?_
      rw [map_mul, map_pow, map_intCast, MvPolynomial.map_map, map_int_aeval, ← factor]
      refine (len_mul _ _).trans (mul_le_mul ?_ ?_ (len_nonneg _) (pow_nonneg (abs_nonneg _) _))
      · exact (seminorm_pow len len_nonneg len_mul len_int _ _).trans
          (pow_le_pow_left₀ (len_nonneg _) (len_int m) u)
      · exact size_aeval len len_nonneg len_zero len_add len_mul len_int hR _ one fun i => hl p i
    have bound : (I4Descenso.sizeZ P : ℝ) ≤ (A * size R) ^ Fintype.card T := by
      obtain h | ⟨a, ha, h⟩ := P.support.eq_empty_or_nonempty.imp id fun h =>
        Finset.exists_mem_eq_sup P.support h fun a => (P.coeff a).natAbs
      · rw [I4Descenso.sizeZ, h, Finset.sup_empty]
        exact le_trans (by simp) (pow_nonneg (zero_le_one.trans AS) _)
      · rw [I4Descenso.sizeZ, h]
        refine le_trans (le_of_eq ?_) ((coeff_le_len _ a).trans big)
        rw [← hP, MvPolynomial.map_map, coeff_map]
        have e : (ArticleI.embed.comp (Int.castRingHom K)) (P.coeff a) = ((P.coeff a : ℤ) : ℂ) := by simp
        rw [e, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact bound.trans (pow_le_pow_right₀ AS cardD)
  · -- the value at the point of index `v`
    let q : T := ((field k c).val, v)
    have bound (p : T) : ‖(m : ℂ) ^ u * aeval (y v p) R‖ ≤ A * size R := by
      rw [norm_mul, norm_pow, Complex.norm_intCast, ← factor]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)
      exact size_aeval (fun z : ℂ => ‖z‖) norm_nonneg norm_zero norm_add_le (fun a b => (norm_mul a b).le)
        (fun n => (Complex.norm_intCast n).le) hR _ one (hy v p)
    rw [value v, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), norm_mul, norm_mul, norm_prod]
    have others : ∏ p ∈ Finset.univ.erase q, ‖(m : ℂ) ^ u * aeval (y v p) R‖ ≤
        (A * size R) ^ (Fintype.card T - 1) := by
      refine (Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => bound p).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
    have head : ‖(m : ℂ) ^ u‖ ≤ A * size R := by
      rw [norm_pow, Complex.norm_intCast]
      calc |(m : ℝ)| ^ u = |(m : ℝ)| ^ u * 1 := (mul_one _).symm
        _ ≤ |(m : ℝ)| ^ u * ((u + 1 : ℝ) ^ Fintype.card I * Λ ^ u) :=
            mul_le_mul_of_nonneg_left rest (zero_le_one.trans mu)
        _ = A * 1 := (mul_one _).symm
        _ ≤ A * size R := mul_le_mul_of_nonneg_left (one_le_size R) (zero_le_one.trans A1)
    have pos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨q⟩
    have ownv : aeval (y v q) R = aeval (fun i => σ v (k v i) + ∑ j, σ v (c v i j) * x v j) R := by
      rw [show y v q = _ from own v]
    rw [ownv]
    set w := ‖aeval (fun i => σ v (k v i) + ∑ j, σ v (c v i j) * x v j) R‖
    calc ‖(m : ℂ) ^ u‖ * w * ∏ p ∈ Finset.univ.erase q, ‖(m : ℂ) ^ u * aeval (y v p) R‖
        ≤ (A * size R) * w * (A * size R) ^ (Fintype.card T - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right head (norm_nonneg _)) others
            (Finset.prod_nonneg fun p _ => norm_nonneg _)
            (mul_nonneg (zero_le_one.trans AS) (norm_nonneg _))
      _ = (A * size R) ^ Fintype.card T * w := by
          conv_rhs => rw [← Nat.sub_add_cancel pos, pow_succ]
          ring
      _ ≤ (A * size R) ^ D * w :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ AS cardD) (norm_nonneg _)

end Forms
end Product

end
end CandidateI.Orbits.NormProduct
